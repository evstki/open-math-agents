// Independent check of both witnesses. Build with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr std::array<unsigned,12> bases{2,3,5,7,11,13,17,19,23,29,31,37};

// Montgomery products for odd moduli below 2^63. Newton iteration computes -1/n mod 2^64.
bool prime(U n) {
    for (U d:bases) {
        if (n%d==0) return n==d;
    }
    if (n<2) return false;
    if (n>=(U(1)<<63)) throw std::runtime_error("range");
    U inv=1;
    for (int i=0;i<6;i++) inv *= 2-n*inv;
    U one=(-n)%n;
    auto mul=[&](U a,U b) {
        Wide z=Wide(a)*b;
        U m=U(z)*(-inv);
        U v=U((z+Wide(m)*n)>>64);
        return v<n ? v:v-n;
    };
    U odd=n-1;
    unsigned s=0;
    while ((odd&1)==0) { odd/=2; ++s; }
    for (U a:bases) {
        U b=U((Wide(a)*one)%n);
        U v=one;
        for (U k=odd;k;k/=2) { if (k&1) v=mul(v,b); b=mul(b,b); }
        if (v==one || v==n-one) continue;
        unsigned j=1;
        for (;j<s;j++) {
            v=mul(v,v);
            if (v==n-one) break;
        }
        if (j==s) return false;
    }
    return true;
}

int main(int argc,char **argv) {
    if(argc!=3) return 1;
    U lo=std::stoull(argv[1]), hi=std::stoull(argv[2]);
    if(lo<1000000000 || hi>10000000000ULL || hi<=lo) return 1;
    std::vector<bool> composite(hi/2+1,false);
    for (U q=3;q<=hi/q;q+=2)
        if (!composite[q/2])
            for (U j=q*q/2;j<composite.size();j+=q) composite[j]=true;
    U bases_seen=0, extra=0, absent=0, peak=0, first=0, last_first=0, largest=0;
    Wide checksum=0;
    for (U p=(lo+1)|1;p<=hi;p+=2) {
        if (composite[p/2]) continue;
        ++bases_seen;
        unsigned hits=0;
        for (U r=p-2;;r+=2*p) {
            if (r >= 100000000000000ULL || 2*r >= Wide(p)*p) throw std::runtime_error("deadline");
            if (!prime(r) || prime(r-2)) continue;
            largest=std::max(largest,r);
            checksum+=r;
            if (++hits==1) {
                last_first=std::max(last_first,r);
                U multiplicity=(r+2)/p-1;
                if (!multiplicity) ++absent;
                if (multiplicity>peak) { peak=multiplicity; first=p; }
            }
            if (hits==2) { ++extra; break; }
        }
    }
    std::string digits;
    do { digits.push_back(char('0'+checksum%10)); checksum/=10; } while(checksum);
    std::reverse(digits.begin(),digits.end());
    std::cout << bases_seen << " " << extra << " " << absent << " " << peak << " " << first
              << " " << last_first << " " << largest << " " << digits << "\n";
}
