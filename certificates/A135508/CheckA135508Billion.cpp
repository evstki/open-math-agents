// Build with a 64-bit FLINT library: c++ -std=c++17 -O3 CheckA135508Billion.cpp -lflint
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

extern "C" int n_is_prime(unsigned long);
using Integer = std::uint64_t;
static_assert(sizeof(unsigned long) == sizeof(Integer));

std::string decimal(__uint128_t n) {
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + n % 10));
        n /= 10;
    } while (n);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

int main(int argc, char** argv) {
    if (argc != 1 && argc != 3) throw std::invalid_argument("give either zero or two interval endpoints");
    const Integer previous_limit = argc == 3 ? std::stoull(argv[1]) : 100000;
    const Integer limit = argc == 3 ? std::stoull(argv[2]) : 1000000000;
    if (previous_limit < 100000 || limit <= previous_limit || limit > 10000000000ULL)
        throw std::invalid_argument("expected 100000 <= low < high <= 10^10");
    constexpr Integer verified_prefix = 100000000000000ULL;
    constexpr Integer block_length = 1u << 20;

    std::vector<unsigned> divisors;
    for (Integer d = 3; d*d <= limit; d += 2) {
        if (n_is_prime(d)) divisors.push_back(d);
    }

    Integer count = 0, second_companions = 0, absent = 0;
    Integer maximum = 0, record_label = 0, largest_first = 0, largest = 0;
    __uint128_t checksum = 0;
    for (Integer low = (previous_limit+1)|1; low <= limit; low += 2*block_length) {
        Integer size = std::min(block_length, (limit-low)/2+1);
        std::vector<char> eligible(size, 1);
        for (Integer d : divisors) {
            Integer multiple = (low+d-1)/d*d;
            if (multiple%2 == 0) multiple += d;
            for (Integer i = (multiple-low)/2; i < size; i += d) eligible[i] = 0;
        }
        for (Integer i = 0; i < size; ++i) {
            if (!eligible[i]) continue;
            Integer p = low+2*i;
            Integer found = 0;
            for (Integer t = 1; found < 2; t += 2) {
                Integer r = t*p-2;
                if (r >= verified_prefix || 2*r >= static_cast<__uint128_t>(p)*p)
                    throw std::runtime_error("companion search passed a certified bound");
                if (r%3 == 0 || !n_is_prime(r)) continue;
                if (r%3 != 2 && n_is_prime(r-2)) continue;

                largest = std::max(largest, r);
                checksum += r;
                if (++found == 1) {
                    if (t == 1) ++absent;
                    if (t-1 > maximum) {
                        maximum = t-1;
                        record_label = p;
                    }
                    largest_first = std::max(largest_first, r);
                }
            }
            ++count;
            ++second_companions;
        }
    }
    std::cout << "bases " << count << "\nsecond companions " << second_companions
              << "\nabsent " << absent << "\nmaximum " << maximum
              << "\nfirst maximizing label " << record_label
              << "\nlargest first companion " << largest_first
              << "\nlargest companion " << largest << "\ncompanion checksum " << decimal(checksum) << '\n';
}
