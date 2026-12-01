// Independent witness enumeration. Build with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using Wide = __uint128_t;
constexpr std::array<unsigned, 12> bases{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

bool prime(U64 n) {
    for (U64 d : bases) {
        if (n % d == 0) return n == d;
    }
    if (n < 2) return false;
    if (n >= (U64(1) << 63)) throw std::runtime_error("Montgomery range exceeded");

    // Invert n modulo 2^64. Each Newton iteration doubles the number of correct bits.
    U64 inverse = 1;
    for (int i = 0; i < 6; ++i) inverse *= 2 - n * inverse;
    const U64 one = (-n) % n;  // 2^64 modulo n
    auto multiply = [&](U64 a, U64 b) {
        const Wide product = Wide(a) * b;
        const U64 correction = U64(product) * (-inverse);
        const U64 value = U64((product + Wide(correction) * n) >> 64);
        return value < n ? value : value - n;
    };

    U64 odd_part = n - 1;
    unsigned twos = 0;
    while ((odd_part & 1) == 0) {
        odd_part /= 2;
        ++twos;
    }
    for (U64 base : bases) {
        U64 power = U64((Wide(base) * one) % n);
        U64 residue = one;
        for (U64 k = odd_part; k; k /= 2) {
            if (k & 1) residue = multiply(residue, power);
            power = multiply(power, power);
        }
        if (residue == one || residue == n - one) continue;
        unsigned j = 1;
        for (; j < twos; ++j) {
            residue = multiply(residue, residue);
            if (residue == n - one) break;
        }
        if (j == twos) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("give the two interval endpoints");
    const U64 low = std::stoull(argv[1]), high = std::stoull(argv[2]);
    if (low < 1000000000 || high <= low || high > 10000000000ULL)
        throw std::invalid_argument("expected 10^9 <= low < high <= 10^10");
    std::vector<bool> composite(high / 2 + 1, false);
    for (U64 q = 3; q <= high / q; q += 2) {
        if (composite[q / 2]) continue;
        for (U64 k = q * q / 2; k < composite.size(); k += q) composite[k] = true;
    }

    U64 count = 0, largest = 0, max_t = 0, record = 0;
    for (U64 p = (low + 1) | 1; p <= high; p += 2) {
        if (composite[p / 2]) continue;
        for (U64 r = p - 2; ; r += 2 * p) {
            if (r >= 100000000000000ULL) throw std::runtime_error("witness cutoff");
            if (r % 3 != 2 || !prime(r)) continue;
            const U64 t = (r + 2) / p;
            if (2 * t >= p) throw std::runtime_error("square cutoff");
            ++count;
            largest = std::max(largest, r);
            if (t > max_t) {
                max_t = t;
                record = p;
            }
            break;
        }
    }
    std::cout << count << " " << largest << " " << max_t << " " << record << '\n';
}
