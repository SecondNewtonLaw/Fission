//
// Created by Dottik on 21/12/2026.
//
#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <iterator>
#include <stdexcept>
#include <type_traits>
#include <utility>

// A vector holding up to `N` trivially copyable elements in place; an instruction rarely has more.
template <typename T, uint32_t N> class InlineList {
    static_assert(std::is_trivially_copyable_v<T> && std::is_trivially_destructible_v<T>);

  public:
    using value_type = T;
    using size_type = size_t;
    using difference_type = std::ptrdiff_t;
    using reference = T &;
    using const_reference = const T &;
    using iterator = T *;
    using const_iterator = const T *;
    using reverse_iterator = std::reverse_iterator<iterator>;
    using const_reverse_iterator = std::reverse_iterator<const_iterator>;

    InlineList() noexcept {}
    InlineList(std::initializer_list<T> values) { assign(values.begin(), values.end()); }
    explicit InlineList(size_t count) { resize(count); }
    template <std::forward_iterator It> InlineList(It first, It last) { assign(first, last); }
    InlineList(const InlineList &other) { assign(other.begin(), other.end()); }
    InlineList(InlineList &&other) noexcept { Take(other); }
    ~InlineList() { Free(); }

    InlineList &operator=(const InlineList &other) {
        if (this != &other)
            assign(other.begin(), other.end());
        return *this;
    }
    InlineList &operator=(InlineList &&other) noexcept {
        if (this != &other) {
            Free();
            m_capacity = N;
            Take(other);
        }
        return *this;
    }

    T *data() noexcept { return m_capacity > N ? m_heap : m_inline; }
    const T *data() const noexcept { return m_capacity > N ? m_heap : m_inline; }
    size_t size() const noexcept { return m_size; }
    size_t capacity() const noexcept { return m_capacity; }
    bool empty() const noexcept { return m_size == 0; }
    iterator begin() noexcept { return data(); }
    iterator end() noexcept { return data() + m_size; }
    const_iterator begin() const noexcept { return data(); }
    const_iterator end() const noexcept { return data() + m_size; }
    const_iterator cbegin() const noexcept { return begin(); }
    const_iterator cend() const noexcept { return end(); }
    reverse_iterator rbegin() noexcept { return reverse_iterator{end()}; }
    reverse_iterator rend() noexcept { return reverse_iterator{begin()}; }
    const_reverse_iterator rbegin() const noexcept { return const_reverse_iterator{end()}; }
    const_reverse_iterator rend() const noexcept { return const_reverse_iterator{begin()}; }

    T &operator[](size_t index) noexcept { return data()[index]; }
    const T &operator[](size_t index) const noexcept { return data()[index]; }
    T &at(size_t index) { return data()[Checked(index)]; }
    const T &at(size_t index) const { return data()[Checked(index)]; }
    T &front() noexcept { return data()[0]; }
    const T &front() const noexcept { return data()[0]; }
    T &back() noexcept { return data()[m_size - 1]; }
    const T &back() const noexcept { return data()[m_size - 1]; }

    void reserve(size_t count) {
        if (count <= m_capacity)
            return;
        auto *grown = new T[count];
        std::copy_n(data(), m_size, grown);
        Free();
        m_heap = grown;
        m_capacity = static_cast<uint32_t>(count);
    }
    void resize(size_t count) {
        Grow(count);
        for (size_t index = m_size; index < count; ++index)
            data()[index] = T{};
        m_size = static_cast<uint32_t>(count);
    }
    void clear() noexcept { m_size = 0; }
    void push_back(const T &value) {
        const T copy = value;
        Grow(m_size + size_t{1});
        data()[m_size++] = copy;
    }
    template <typename... Args> T &emplace_back(Args &&...args) {
        push_back(T{std::forward<Args>(args)...});
        return back();
    }
    void pop_back() noexcept { --m_size; }
    template <std::forward_iterator It> void assign(It first, It last) {
        m_size = 0;
        Grow(static_cast<size_t>(std::distance(first, last)));
        for (; first != last; ++first)
            data()[m_size++] = *first;
    }
    void assign(size_t count, const T &value) {
        const T copy = value;
        m_size = 0;
        Grow(count);
        std::fill_n(data(), count, copy);
        m_size = static_cast<uint32_t>(count);
    }
    iterator insert(const_iterator at, const T &value) {
        const T copy = value;
        return insert(at, &copy, &copy + 1);
    }
    // [first, last) must not point into this list
    template <std::forward_iterator It> iterator insert(const_iterator at, It first, It last) {
        const auto position = at - begin();
        const auto count = static_cast<size_t>(std::distance(first, last));
        Grow(m_size + count);
        std::copy_backward(begin() + position, end(), end() + count);
        std::copy(first, last, begin() + position);
        m_size += static_cast<uint32_t>(count);
        return begin() + position;
    }
    iterator erase(const_iterator at) { return erase(at, at + 1); }
    iterator erase(const_iterator first, const_iterator last) {
        const auto position = first - begin();
        std::copy(last, static_cast<const_iterator>(end()), begin() + position);
        m_size -= static_cast<uint32_t>(last - first);
        return begin() + position;
    }

  private:
    size_t Checked(size_t index) const {
        if (index >= m_size)
            throw std::out_of_range("operand index out of range");
        return index;
    }
    void Grow(size_t count) {
        if (count > m_capacity)
            reserve(std::max<size_t>(count, m_capacity * size_t{2}));
    }
    void Free() noexcept {
        if (m_capacity > N)
            delete[] m_heap;
    }
    void Take(InlineList &other) noexcept {
        m_size = other.m_size;
        if (other.m_capacity > N) {
            m_heap = other.m_heap;
            m_capacity = other.m_capacity;
            other.m_capacity = N;
        } else
            std::copy_n(other.m_inline, m_size, m_inline);
        other.m_size = 0;
    }

    uint32_t m_size = 0, m_capacity = N;
    union {
        T m_inline[N];
        T *m_heap;
    };
};
