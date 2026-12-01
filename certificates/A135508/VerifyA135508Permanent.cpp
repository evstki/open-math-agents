// Independent replay using a segmented sieve over every odd integer.
#include <algorithm>
#include <string>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using U = uint64_t;
struct Target { U p, cursor, seen, want; };
int main(int argc,char** argv){
    if(argc!=4) return 1;
    U lo=std::stoull(argv[1]), hi=std::stoull(argv[2]), end=std::stoull(argv[3]);
    if (lo < 100000 || lo >= hi || hi > 100000000 || end >= hi*hi)
        throw std::invalid_argument("expected 100000 <= low < high <= 100000000 and end < high squared");
    std::vector<char> sieve(hi+1,1);
    std::vector<U> primes;
    for(U v=2;v<=hi;++v) if(sieve[v]){
        primes.push_back(v);
        for(U j=v*v;j<=hi;j+=v) sieve[j]=0;
    }
    std::vector<Target> targets;
    U need=0, maximum=0;
    for(U p:primes) if(lo<p && p<=hi){
        unsigned d=0,l=0;
        while((U(1)<<d)<3*p) ++d;
        while((U(1)<<(l+1))<=p) ++l;
        U want=(28*d*d+2*l-1)/(2*l);
        U r=p-2;
        while(r%3!=2) r+=2*p;
        targets.push_back({p,r,0,want}); need+=want;
    }
    U total=targets.size();
    U stride=1<<25;
    std::vector<uint64_t> composite((stride+63)/64);
    for(U low=1;low<=end;low+=2*stride){
        U high=std::min(end+1,low+2*stride);
        std::fill(composite.begin(),composite.end(),0);
        for(U s:primes){
            if(s==2)continue;
            if(s*s>=high)break;
            U y=std::max(s*s,(low+s-1)/s*s);
            if(!(y%2)) y+=s;
            for(U i=(y-low)/2;low+2*i<high;i+=s)
                composite[i>>6] |= U(1)<<(i&63);
        }
        for(auto& t:targets){
            if(t.seen==t.want)continue;
            for(;t.cursor<high;t.cursor+=6*t.p){
                U i=(t.cursor-low)/2;
                if((composite[i>>6]>>(i&63))&1)continue;
                if(2*t.cursor>=t.p*t.p)throw std::runtime_error("late");
                if(++t.seen==t.want){maximum=std::max(maximum,t.cursor); break;}
            }
        }
        targets.erase(std::remove_if(targets.begin(),targets.end(), [](const Target& t){return t.seen==t.want;}), targets.end());
    }
    if(!targets.empty()) throw std::runtime_error("too few");
    std::cout<<total<<" "<<need<<" "<<maximum<<"\n";
}
