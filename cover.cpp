// Greedy signed differences, Kimberling 13, C++20. Indices start at 1.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <memory>
#include <string>
#include <vector>

using I = std::int64_t;
using W = std::uint64_t;
constexpr I words = 4096, span = 64 * words;
struct Page {
    W used[words]{};
    std::uint32_t link[words]{};
};

// A link at a full word skips a run of full words. The forward links
// never cross a live hole. We release whole pages beyond the search.
class Set {
    std::vector<std::unique_ptr<Page>> pages;
    W word(I k) const {
        auto p = pages[k / words].get();
        return p ? p->used[k % words] : 0;
    }
    I jump(I k) const {
        auto p = pages[k / words].get();
        return p ? p->link[k % words] : 0;
    }
public:
    I first = 1, top = 0;
    explicit Set(I last) : pages(last / span + 3) {}
    W slice(I i) const {
        I k = i >> 6, r = i & 63;
        W w = word(k) >> r;
        return r ? w | (word(k+1) << (64-r)) : w;
    }
    I skip(I i) {
        I k = i >> 6, j = jump(k);
        if (!j) return i;
        while (auto t = jump(j)) {
            pages[k / words]->link[k % words] = t;
            k = j;
            j = t;
        }
        pages[k / words]->link[k % words] = j;
        return 64 * j;
    }
    void insert(I i) {
        I k = i >> 6;
        auto& p = pages[k / words];
        if (!p) p = std::make_unique<Page>();
        W& w = p->used[k % words];
        W bit = W(1) << (i & 63);
        assert(!(w & bit));
        w |= bit;
        if (!~w) p->link[k % words] = k+1;
        top = std::max(top, i);
    }
    void occupy(I i, Set* mirror = nullptr) {
        assert(i >= first);
        insert(i);
        if (i != first) return;
        I start = first / span;
        while (true) {
            W holes = ~slice(first);
            if (holes) {
                first += std::countr_zero(holes);
                break;
            }
            first = skip(first+64);
        }
        for (I q = start; q < first / span; ++q) {
            pages[q].reset();
            if (mirror) mirror->pages[mirror->pages.size()-3-q].reset();
        }
    }
};

// Find the first u with both u and offset+u free. The shift aligns
// the two sets. No feasible bit in the next 64 can escape a failed test.
I find_free(Set& steps, Set& sites, I offset, I limit) {
    I u = std::max(steps.first, sites.first-offset);
    while (u <= limit) {
        W d = steps.slice(u), y = sites.slice(offset+u), ok = ~(d|y);
        if (ok) return u + std::countr_zero(ok);
        u += 64;
        if (u > limit) break;
        if (!~d) u = steps.skip(u);
        else if (!~y) u = sites.skip(offset+u)-offset;
    }
    return limit+1;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc < 2 || argc > 3) {
        std::cerr << "usage: cover count [display-first]\n";
        return 2;
    }
    const I end = std::stoll(argv[1]), show = argc > 2 ? std::stoll(argv[2]) : 0;
    if (end < 2 || end > 100000000000LL) return 2;
    // After k moves the height is at most 2k+1 (Walk.height).
    // Reflect a whole page to a whole page, reversing words and bits.
    const I b = (2*end/span+2)*span-1;
    Set vertices(b), reversed(b), pos(b), neg(b);
    I x = 1, d = 0, negatives = 0;
    int run = 0, high = 0, low = 0;
    reversed.insert(b-x);
    vertices.occupy(x, &reversed);
    for (I k = 2; k <= end; ++k) {
        I lim = x-vertices.first;
        I q = find_free(neg, reversed, b-x, lim);
        if (q <= lim) {
            neg.occupy(q);
            d = -q;
            ++negatives;
            run = std::min(0,run)-1;
            low = std::min(low,run);
        } else {
            q = find_free(pos, vertices, x, 2*k-1-x);
            assert(x+q <= 2*k-1);
            pos.occupy(q);
            d = q;
            run = std::max(0,run)+1;
            high = std::max(high,run);
        }
        x += d;
        reversed.insert(b-x);
        vertices.occupy(x, &reversed);
        if (k <= show || !(k & (k-1)) || k == end || high >= 3 || low <= -3) {
            std::cout << k << ' ' << x << ' ' << d << ' ' << negatives
                      << ' ' << vertices.first << ' ' << pos.first << ' ' << neg.first
                      << ' ' << vertices.top << ' ' << pos.top << ' ' << neg.top
                      << ' ' << high << ' ' << -low << '\n' << std::flush;
        }
        if (high >= 3 || low <= -3) return 1;
    }
}
