// Verify enough ordinary prime companions before each square for all bases in an interval.
// Compile with c++ -O3 -std=c++17. Default interval: 100000 < p <= 1000000.
#include <algorithm>
#include <string>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U64 = std::uint64_t;
struct Base {
    U64 p, next, remaining;
};

unsigned ceil_log2(U64 n) {
    unsigned result = 0;
    for (--n; n; n >>= 1) ++result;
    return result;
}

std::vector<unsigned> primes_through(unsigned end) {
    std::vector<bool> prime(end + 1, true);
    std::vector<unsigned> result;
    for (unsigned p = 2; p <= end; ++p) {
        if (!prime[p]) continue;
        result.push_back(p);
        for (U64 i = U64(p)*p; i <= end; i += p) prime[i] = false;
    }
    return result;
}

int main(int argc, char** argv) {
    U64 low = argc > 1 ? std::stoull(argv[1]) : 100000;
    U64 high = argc > 2 ? std::stoull(argv[2]) : 1000000;
    if (argc > 3 || low < 100000 || low >= high || high > 100000000)
        throw std::invalid_argument("expected 100000 <= low < high <= 100000000");
    auto primes = primes_through(static_cast<unsigned>(high));
    std::vector<Base> bases;
    U64 needed = 0;
    for (U64 p : primes) {
        if (p <= low) continue;
        U64 d = ceil_log2(3*p), floor_log = ceil_log2(p)-1;
        U64 exponent = (28*d*d + floor_log-1)/floor_log;
        U64 count = (exponent+1)/2;
        U64 r = (p%3 == 1 ? 1 : 5)*p-2;
        bases.push_back({p,(r-5)/6,count});
        needed += count;
    }
    U64 total = bases.size(), greatest = 0;
    constexpr U64 span = 1U << 20;
    std::vector<unsigned char> available(span);
    for (U64 start = 0; !bases.empty(); start += span) {
        U64 stop = start + span;
        std::fill(available.begin(), available.end(), 1);
        // Only integers 6*i+5 are represented. Cross out composites from ell^2.
        if (6*stop + 5 >= high*high) throw std::runtime_error("sieve-prime range exhausted");
        for (U64 ell : primes) {
            if (ell < 5) continue;
            if (ell*ell >= 6*stop+5) break;
            // Smallest positive multiple of ell congruent to 5 modulo 6 at or after ell^2.
            U64 multiplier = ell+4; // ell=1 mod 6 gives multiplier=5 mod 6
            if (ell%6 == 5) multiplier = ell+2;
            U64 first = (ell*multiplier-5)/6;
            if (first < start) first += (start-first+ell-1)/ell*ell;
            for (U64 i = first; i < stop; i += ell) available[i-start] = 0;
        }
        for (Base& base : bases) {
            for (; base.next < stop; base.next += base.p) {
                if (!available[base.next-start]) continue;
                U64 r = 6*base.next+5;
                if (2*r >= base.p*base.p) throw std::runtime_error("square deadline missed");
                if (--base.remaining == 0) {
                    greatest = std::max(greatest, r);
                    break;
                }
            }
        }
        bases.erase(std::remove_if(bases.begin(),bases.end(),
            [](const Base& b){ return !b.remaining; }),bases.end());
    }
    std::cout << "bases " << total << "\ncompanions " << needed
              << "\nlargest companion " << greatest << "\n";
}
