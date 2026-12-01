// Verify square deadlines for all prime bases low < p <= high.
// Build with 64-bit FLINT: c++ -O3 -std=c++17 CheckA135508SquareRange.cpp -lflint
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

extern "C" int n_is_prime(unsigned long);
using U64 = std::uint64_t;
static_assert(sizeof(unsigned long) == sizeof(U64));

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("give the two interval endpoints");
    const U64 low = std::stoull(argv[1]), high = std::stoull(argv[2]);
    if (low < 1000000000 || high <= low || high > 1000000000000ULL)
        throw std::invalid_argument("expected 10^9 <= low < high <= 10^12");

    std::vector<unsigned> divisors;
    for (U64 d = 3; d*d <= high; d += 2)
        if (n_is_prime(d)) divisors.push_back(static_cast<unsigned>(d));

    constexpr U64 span = 1U << 18;
    std::vector<unsigned char> composite(span);
    U64 count = 0, largest = 0, max_t = 0, record = 0;
    for (U64 first = ((low+1) | 1); first <= high; first += 2*span) {
        const U64 length = std::min(span, (high-first)/2+1);
        std::fill(composite.begin(), composite.begin()+length, 0);
        for (U64 d : divisors) {
            U64 start = ((first+d-1)/d)*d;
            if (!(start%2)) start += d;
            for (U64 i = (start-first)/2; i < length; i += d) composite[i] = 1;
        }
        for (U64 i = 0; i < length; ++i) {
            if (composite[i]) continue;
            const U64 p = first+2*i;
            U64 t = (p%3 == 1) ? 1 : 5;
            for (;; t += 6) {
                // Both tp-2 and its double precede the square if 2t < p.
                if (2*t >= p || t > UINT64_MAX/p)
                    throw std::runtime_error("companion was not certified before the square");
                const U64 r = t*p-2;
                if (!n_is_prime(r)) continue;
                if (r%3 != 2 || r <= 5) throw std::logic_error("wrong residue");
                ++count;
                largest = std::max(largest, r);
                if (t > max_t) { max_t = t; record = p; }
                break;
            }
        }
    }
    std::cout << "bases " << count << "\nlargest witness " << largest
              << "\nmaximum multiplier " << max_t << "\nfirst base attaining maximum " << record << '\n';
}
