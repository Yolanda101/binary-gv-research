#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

using Count = std::uint64_t;
static Count powi(Count a, unsigned n) {
    Count result = 1;
    while (n--) result *= a;
    return result;
}
int main() {
    Count codes = 0, masks = 0, weights = 0;
    for (unsigned n = 0; n <= 4; ++n) {
        const unsigned words = 1U << n;
        for (unsigned code = 0; code < (1U << words); ++code) {
            const Count size = std::popcount(code);
            ++codes;
            std::array<Count, 16> collision{};
            std::array<Count, 5> distance{};
            for (unsigned x = 0; x < words; ++x) if (code & (1U<<x))
                for (unsigned y = 0; y < words; ++y) if (code & (1U<<y))
                    ++distance[std::popcount(x^y)];
            for (unsigned mask = 0; mask < words; ++mask) {
                std::array<Count, 16> bins{};
                for (unsigned x = 0; x < words; ++x)
                    if (code & (1U<<x)) ++bins[x & mask];
                for (Count bin : bins) collision[mask] += bin*bin;
                assert(size*size <= powi(2,std::popcount(mask))*collision[mask]);
                ++masks;
            }
            for (Count keep = 0; keep <= 4; ++keep) {
                const Count omit = 4-keep;
                Count weighted = 0, direct = 0;
                for (unsigned mask = 0; mask < words; ++mask) {
                    const unsigned retained = std::popcount(mask);
                    weighted += powi(keep,retained)*powi(omit,n-retained)*collision[mask];
                }
                for (unsigned d = 0; d <= n; ++d)
                    direct += distance[d]*powi(omit,d)*powi(4,n-d);
                assert(weighted == direct);
                assert(powi(2*omit+keep,n)*size*size <= powi(2,n)*weighted);
                ++weights;
            }
        }
    }
    assert(codes == 65814 && masks == 1050698 && weights == 329070);
    std::cout<<codes<<" code subsets, "<<masks<<" fixed masks, "<<weights<<" weighted identities and inequalities.\n";
}
