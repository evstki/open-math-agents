// Build with a 64-bit FLINT library: c++ -std=c++17 -O3 CheckA135508Billion.cpp -lflint
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

extern "C" int n_is_prime(unsigned long);
using Integer = std::uint64_t;
static_assert(sizeof(unsigned long) == sizeof(Integer));

int main() {
    constexpr Integer previous_limit = 100000;
    constexpr Integer limit = 1000000000;
    constexpr Integer verified_prefix = 100000000000000ULL;
    constexpr Integer block_length = 1u << 20;

    std::vector<unsigned> divisors;
    for (Integer d = 3; d*d <= limit; d += 2) {
        if (n_is_prime(d)) divisors.push_back(d);
    }

    Integer count = 0, second_companions = 0, absent = 0;
    Integer maximum = 0, record_label = 0, largest_first = 0, largest = 0, checksum = 0;
    for (Integer low = previous_limit+1; low <= limit; low += 2*block_length) {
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
                if (r >= verified_prefix || 2*r >= p*p)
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
              << "\nlargest companion " << largest << "\ncompanion checksum " << checksum << '\n';
}
