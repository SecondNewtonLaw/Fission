//
// Created by Dottik on 5/10/2026.
//
#pragma once
#include <array>
#include <atomic>
#include <cstddef>
#include <memory>
#include <new>
#include <utility>
#include <vector>

#ifdef FISSION_USE_MIMALLOC
#include <mimalloc.h>
#endif

namespace Fission {
    template <typename T>
    using Allocator =
#ifdef FISSION_USE_MIMALLOC
        mi_stl_allocator<T>;
#else
        std::allocator<T>;
#endif

    // Pool for the objects one decompile creates. Every live allocation holds the arena, so a node that outlives its
    // decompile (a lifter member reset on the next run, an exception rethrown on the caller) still frees into it.
    // Single-threaded: only the thread that installed it allocates, and nothing frees concurrently.
    class NodeArena {
      public:
        static NodeArena *&Current() {
            thread_local NodeArena *current = nullptr;
            return current;
        }

        void *Allocate(std::size_t bytes, std::size_t alignment) {
            if (bytes > kLargest || alignment > kGranule)
                return Hold(::operator new(bytes, std::align_val_t{alignment}));
            const std::size_t slot = (bytes + kGranule - 1) / kGranule;
            if (auto *&freed = m_freed[slot]; freed)
                return Hold(std::exchange(freed, freed->next));
            if (const std::size_t size = slot * kGranule; m_room < size) {
                m_chunks.push_back(std::make_unique_for_overwrite<Granule[]>(kChunk / kGranule));
                m_next = reinterpret_cast<std::byte *>(m_chunks.back().get());
                m_room = kChunk;
            }
            m_room -= slot * kGranule;
            return Hold(std::exchange(m_next, m_next + slot * kGranule));
        }

        void Deallocate(void *pointer, std::size_t bytes, std::size_t alignment) noexcept {
            if (bytes > kLargest || alignment > kGranule)
                ::operator delete(pointer, std::align_val_t{alignment});
            else {
                auto *&freed = m_freed[(bytes + kGranule - 1) / kGranule];
                freed = ::new (pointer) Freed{freed};
            }
            Release();
        }

        void Release() noexcept {
            if (m_holds.fetch_sub(1, std::memory_order_acq_rel) == 1)
                delete this;
        }

      private:
        static constexpr std::size_t kGranule = 16, kLargest = 1024, kChunk = 256 * 1024;
        struct alignas(kGranule) Granule {
            std::byte bytes[kGranule];
        };
        struct Freed {
            Freed *next;
        };

        void *Hold(void *pointer) {
            m_holds.fetch_add(1, std::memory_order_relaxed);
            return pointer;
        }

        // nodes of every size sit side by side in the order they were made, so a parent and its children share cache lines
        std::vector<std::unique_ptr<Granule[]>> m_chunks;
        std::byte *m_next = nullptr;
        std::size_t m_room = 0;
        std::array<Freed *, kLargest / kGranule + 1> m_freed{};
        std::atomic<std::size_t> m_holds{1};
    };

    template <typename T> struct ArenaAllocator {
        using value_type = T;
        NodeArena *arena;

        explicit ArenaAllocator(NodeArena *arena) noexcept : arena(arena) {}
        template <typename U> ArenaAllocator(const ArenaAllocator<U> &other) noexcept : arena(other.arena) {}

        T *allocate(std::size_t count) { return static_cast<T *>(arena->Allocate(count * sizeof(T), alignof(T))); }
        void deallocate(T *pointer, std::size_t count) noexcept { arena->Deallocate(pointer, count * sizeof(T), alignof(T)); }

        template <typename U> bool operator==(const ArenaAllocator<U> &other) const noexcept { return arena == other.arena; }
    };

    // Installs a fresh arena on this thread for the scope's lifetime.
    class NodeArenaScope {
      public:
        NodeArenaScope() : m_arena(new NodeArena), m_previous(NodeArena::Current()) { NodeArena::Current() = m_arena; }
        ~NodeArenaScope() {
            NodeArena::Current() = m_previous;
            m_arena->Release();
        }
        NodeArenaScope(const NodeArenaScope &) = delete;
        NodeArenaScope &operator=(const NodeArenaScope &) = delete;

      private:
        NodeArena *m_arena;
        NodeArena *m_previous;
    };

    template <typename T, typename... Args> std::shared_ptr<T> MakeShared(Args &&...args) {
        if (auto *arena = NodeArena::Current())
            return std::allocate_shared<T>(ArenaAllocator<T>{arena}, std::forward<Args>(args)...);
#ifdef FISSION_USE_MIMALLOC
        return std::allocate_shared<T>(Allocator<T>{}, std::forward<Args>(args)...);
#else
        return std::make_shared<T>(std::forward<Args>(args)...);
#endif
    }
} // namespace Fission
