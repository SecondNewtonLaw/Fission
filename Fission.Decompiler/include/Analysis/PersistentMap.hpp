//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include <bit>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>

namespace Fission {

    // A map from numbers whose copies share what they have in common: copying takes no time, a change rebuilds the way down to the entry,
    // and what works on two maps passes over the parts they share. Copies must stay on one thread.
    // `Marks` gives bits for a value; a visit can be kept to the entries that have some of them.
    template <typename Value, uint8_t (*Marks)(const Value &)> class PersistentMap {
        struct Node;
        struct Leaf;
        struct Branch;

        // counts who holds a node
        class Ref {
            Node *m_node = nullptr;

          public:
            Ref() = default;
            Ref(std::nullptr_t) {}
            explicit Ref(Node *node) : m_node(node) {
                if (m_node)
                    ++m_node->references;
            }
            Ref(const Ref &other) : Ref(other.m_node) {}
            Ref(Ref &&other) noexcept : m_node(std::exchange(other.m_node, nullptr)) {}
            Ref &operator=(Ref other) noexcept {
                std::swap(m_node, other.m_node);
                return *this;
            }
            ~Ref() {
                if (!m_node || --m_node->references != 0)
                    return;
                if (m_node->bit != 0)
                    delete static_cast<Branch *>(m_node);
                else
                    delete static_cast<Leaf *>(m_node);
            }

            [[nodiscard]] Node *get() const { return m_node; }
            Node &operator*() const { return *m_node; }
            Node *operator->() const { return m_node; }
            explicit operator bool() const { return m_node != nullptr; }
            bool operator==(const Ref &other) const = default;
        };

        // A trie over the bits of the keys. A branch parts its keys by the highest bit they differ in, so a set of keys has one shape.
        struct Node {
            uint32_t references = 0;
            // of a branch, one of those below
            uint32_t key = 0;
            // 0 for a leaf
            uint32_t bit = 0;
            uint8_t marks = 0;
        };
        struct Leaf : Node {
            Value value;
        };
        struct Branch : Node {
            Ref sides[2];
        };

        Ref m_root;

        static Value &ValueOf(Node &node) { return static_cast<Leaf &>(node).value; }
        static Ref *SidesOf(Node &node) { return static_cast<Branch &>(node).sides; }
        static size_t SideOf(const Node &branch, const uint32_t key) { return (key & branch.bit) != 0; }
        // whether a key like this would be below the branch
        static bool Covers(const Node &branch, const uint32_t key) { return ((key ^ branch.key) & ~(branch.bit * 2 - 1)) == 0; }

        static Ref MakeLeaf(const uint32_t key, Value value) {
            auto *leaf = new Leaf{{0, key, 0, Marks(value)}, std::move(value)};
            return Ref{leaf};
        }

        static Ref Join(Ref one, Ref other) {
            const uint32_t bit = std::bit_floor(one->key ^ other->key);
            const bool swapped = (one->key & bit) != 0;
            const auto marks = static_cast<uint8_t>(one->marks | other->marks);
            auto *branch = new Branch{{0, one->key, bit, marks}, {}};
            branch->sides[swapped] = std::move(one);
            branch->sides[!swapped] = std::move(other);
            return Ref{branch};
        }

        // the branch with other sides
        static Ref With(const Ref &branch, Ref low, Ref high) {
            if (low == SidesOf(*branch)[0] && high == SidesOf(*branch)[1])
                return branch;
            if (!low || !high)
                return low ? low : high;
            const auto marks = static_cast<uint8_t>(low->marks | high->marks);
            auto *copy = new Branch{{0, low->key, branch->bit, marks}, {std::move(low), std::move(high)}};
            return Ref{copy};
        }

        static Node *Lookup(Node *node, const uint32_t key) {
            while (node && node->bit != 0)
                node = SidesOf(*node)[SideOf(*node, key)].get();
            return node && node->key == key ? node : nullptr;
        }

        static void Put(Ref &at, const uint32_t key, Value &&value) {
            if (!at) {
                at = MakeLeaf(key, std::move(value));
            } else if (at->bit == 0 ? at->key != key : !Covers(*at, key)) {
                at = Join(MakeLeaf(key, std::move(value)), std::move(at));
            } else if (at->bit == 0) {
                if (at->references == 1) {
                    at->marks = Marks(value);
                    ValueOf(*at) = std::move(value);
                } else {
                    at = MakeLeaf(key, std::move(value));
                }
            } else {
                if (at->references != 1)
                    at = Ref{new Branch{{0, at->key, at->bit, at->marks}, {SidesOf(*at)[0], SidesOf(*at)[1]}}};
                Ref *sides = SidesOf(*at);
                Put(sides[SideOf(*at, key)], key, std::move(value));
                at->marks = static_cast<uint8_t>(sides[0]->marks | sides[1]->marks);
            }
        }

        static Ref Without(const Ref &at, const uint32_t key) {
            if (at->bit == 0)
                return nullptr;
            const Ref *sides = SidesOf(*at);
            return SideOf(*at, key) ? With(at, sides[0], Without(sides[1], key)) : With(at, Without(sides[0], key), sides[1]);
        }

        template <typename Test> static Ref Filtered(const Ref &at, const uint8_t marks, const Test &goes) {
            if (!at || (marks != 0 && (at->marks & marks) == 0))
                return at;
            if (at->bit == 0)
                return goes(at->key, std::as_const(ValueOf(*at))) ? nullptr : at;
            const Ref *sides = SidesOf(*at);
            Ref low = Filtered(sides[0], marks, goes);
            return With(at, std::move(low), Filtered(sides[1], marks, goes));
        }

        template <typename Change> static Ref Changed(const Ref &at, const uint8_t marks, const Change &change) {
            if (!at || (at->marks & marks) == 0)
                return at;
            if (at->bit == 0) {
                std::optional<Value> value = change(std::as_const(ValueOf(*at)));
                return value ? MakeLeaf(at->key, std::move(*value)) : at;
            }
            const Ref *sides = SidesOf(*at);
            Ref low = Changed(sides[0], marks, change);
            return With(at, std::move(low), Changed(sides[1], marks, change));
        }

        template <typename Test> static bool Any(const Node *at, const uint8_t marks, const Test &test) {
            if (!at || (at->marks & marks) == 0)
                return false;
            auto &node = const_cast<Node &>(*at);
            return at->bit == 0 ? test(at->key, std::as_const(ValueOf(node)))
                                : Any(SidesOf(node)[0].get(), marks, test) || Any(SidesOf(node)[1].get(), marks, test);
        }

        // what is under the same key in both and passes the test
        template <typename Test> static Ref Common(const Ref &one, const Ref &other, const Test &stays) {
            if (one == other || !one)
                return one;
            if (!other)
                return nullptr;
            if (one->bit == 0 || other->bit == 0) {
                const Ref &leaf = one->bit == 0 ? one : other;
                Node *const found = Lookup(leaf == one ? other.get() : one.get(), leaf->key);
                Node *const mine = leaf == one ? one.get() : found, *const theirs = leaf == one ? found : other.get();
                return found && (mine == theirs || stays(std::as_const(ValueOf(*mine)), std::as_const(ValueOf(*theirs)))) ? Ref{mine} : nullptr;
            }
            if (one->bit > other->bit)
                return Covers(*one, other->key) ? Common(SidesOf(*one)[SideOf(*one, other->key)], other, stays) : nullptr;
            if (one->bit < other->bit)
                return Covers(*other, one->key) ? Common(one, SidesOf(*other)[SideOf(*other, one->key)], stays) : nullptr;
            if (!Covers(*one, other->key))
                return nullptr;
            Ref low = Common(SidesOf(*one)[0], SidesOf(*other)[0], stays);
            return With(one, std::move(low), Common(SidesOf(*one)[1], SidesOf(*other)[1], stays));
        }

        template <typename Test> static bool Equal(const Ref &one, const Ref &other, const Test &same) {
            if (one == other)
                return true;
            if (!one || !other || one->bit != other->bit)
                return false;
            if (one->bit == 0)
                return one->key == other->key && same(std::as_const(ValueOf(*one)), std::as_const(ValueOf(*other)));
            return Covers(*one, other->key) && Equal(SidesOf(*one)[0], SidesOf(*other)[0], same) && Equal(SidesOf(*one)[1], SidesOf(*other)[1], same);
        }

      public:
        [[nodiscard]] bool Empty() const { return !m_root; }
        void Clear() { m_root = nullptr; }

        // null when there is none; good until the map changes
        [[nodiscard]] const Value *Find(const uint32_t key) const {
            Node *const leaf = Lookup(m_root.get(), key);
            return leaf ? &ValueOf(*leaf) : nullptr;
        }

        void Set(const uint32_t key, Value value) { Put(m_root, key, std::move(value)); }

        void Erase(const uint32_t key) {
            if (Lookup(m_root.get(), key))
                m_root = Without(m_root, key);
        }

        // drops the entries `goes(key, value)` holds for, of those with one of the marks, or of all for 0
        template <typename Test> void EraseIf(const uint8_t marks, const Test &goes) { m_root = Filtered(m_root, marks, goes); }

        // `change(value)` gives the value to put in place, or none, for the entries with one of the marks
        template <typename Change> void Update(const uint8_t marks, const Change &change) { m_root = Changed(m_root, marks, change); }

        template <typename Test> [[nodiscard]] bool AnyOf(const uint8_t marks, const Test &test) const { return Any(m_root.get(), marks, test); }

        // Keeps the entries that are in both and, unless they are the same one, pass `stays(mine, theirs)`; whether any went.
        template <typename Test> bool Intersect(const PersistentMap &other, const Test &stays) {
            Ref common = Common(m_root, other.m_root, stays);
            const bool changed = common != m_root;
            m_root = std::move(common);
            return changed;
        }

        // `same(mine, theirs)` compares values not known to be one object
        template <typename Test> [[nodiscard]] bool EqualTo(const PersistentMap &other, const Test &same) const { return Equal(m_root, other.m_root, same); }
    };

} // namespace Fission
