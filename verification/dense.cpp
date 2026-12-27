// C++20. Subset-only four-sum verifier for high intervals. No point fallback.
// The default triple subset and fingerprint rule agree with sieve.cpp.
// With the positive flag all four indices start at one.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using U = unsigned long long;
using Offset = std::uint32_t;
using Words = std::vector<U>;
static_assert(std::numeric_limits<U>::digits == 64);
constexpr U one = 1, full = ~U(0), limit = 100000000000000ULL;
constexpr int bits = 27;
constexpr U bucket = one << bits, period = one << 30;
constexpr U tile = one << 24, halo = one << 25;
static_assert(tile % 64 == 0 && period % tile == 0 && bits <= 32);
constexpr U oct(U i) { return (i*(2*i*i+1))/3; }

static U number(const char* p) {
    U x = 0;
    if (!*p) throw std::invalid_argument("empty number");
    for (; *p; ++p) {
        if (*p<'0' || *p>'9') throw std::invalid_argument("bad digit");
        x = x*10+(*p-'0');
        if (x>limit) throw std::invalid_argument("over limit");
    }
    return x;
}

struct Record {
    U a, b, hits = 0, probes = 0, hash = 14695981039346656037ULL;
    void print() const {
        if (hits != b-a+1) throw std::runtime_error("word count mismatch");
        std::printf("%llu,%llu,%llu,0,%llu,%016llx\n", a,b,hits,probes,hash);
    }
};

struct Pairs {
    const bool positive;
    Words o, start;
    std::vector<Offset> offset;
    // Each pair with value P is kept in bucket P >> bits with its low bits.
    template<class Emit> void enumerate(U end, Emit emit) const {
        for (auto i=o.begin(); i!=o.end() && *i<=end; ++i)
            for (auto j=o.begin(); j<=i && *j+*i<=end; ++j)
                emit(*j+*i);
    }
    Pairs(U end, bool pos):positive(pos) {
        for (U i=positive?1:0; oct(i)<=end; ++i) o.push_back(oct(i));
        U top=end/2;
        start.assign((top>>bits)+2,0);
        enumerate(top,[&](U p) { ++start[(p>>bits)+1]; });
        for (U i=1; i<start.size(); ++i) start[i]+=start[i-1];
        offset.resize(start.back());
        auto next=start;
        enumerate(top,[&](U p) { offset[next[p>>bits]++]=Offset(p&(bucket-1)); });
        for (U i=1; i<start.size(); ++i) {
            if (next[i-1]!=start[i]) throw std::runtime_error("bucket mismatch");
            std::sort(offset.begin()+start[i-1],offset.begin()+start[i]);
        }
    }
    // Mark every c+P in [a,b) with P<=c, where c is a single term.
    void mark(U* out,U a,U b) const {
        for (auto ci=std::lower_bound(o.begin(),o.end(),(a+1)/2);ci!=o.end() && *ci<b;++ci) {
            const U c=*ci, low=(a>c?a-c:0), high=std::min(c+1,b-c);
            for (U j=low>>bits; (j<<bits)<high; ++j) {
                const U base=j<<bits;
                const auto x=offset.begin()+start[j], y=offset.begin()+start[j+1];
                const auto first=base<low?std::lower_bound(x,y,Offset(low-base)):x;
                const auto last=base+bucket<=high?y:std::lower_bound(first,y,Offset(high-base));
                for (auto p=first; p!=last; ++p) {
                    const U v=base+*p+c-a;
                    out[v/64] |= one<<(v%64);
                }
            }
        }
    }
};

template<U d> static inline U fetch(const U* f) {
    const U* x=f-d/64;
    if constexpr (d%64==0) return *x;
    else return (*x<<(d%64)) | (x[-1]>>(64-d%64));
}
template<U base, std::size_t... j>
static inline U initial(const U* f,std::index_sequence<j...>) {
    return (fetch<oct(j+base)>(f) | ...);
}
static inline U fetch(const U* f,U d) {
    const U* x=f-d/64;
    unsigned k=d%64;
    return k==0 ? *x : (*x<<k) | (x[-1]>>(64-k));
}

#ifndef PREFIX
#define PREFIX 26
#endif
static constexpr unsigned prefix=PREFIX;
static_assert(prefix>=1 && oct(prefix)<=halo);
static Record segment(const Pairs& table,U a,U b) {
    const U lo=(a/64)*64-halo;
    Words f((b-lo)/64+1);
    for (U x=lo; x<=b; x+=tile)
        table.mark(f.data()+(x-lo)/64,x,std::min(b+1,x+tile));
    Record r{a,b};
    for (U i=(a-lo)/64;i<=(b-lo)/64;++i) {
        const U* p=f.data()+i;
        using Indices=std::make_index_sequence<prefix>;
        U w=table.positive?initial<1>(p,Indices{}):initial<0>(p,Indices{});
        r.probes+=prefix;
        const U from=lo+64*i;
        U keep=full;
        if (a>from) keep&=full<<(a-from);
        if (b<from+63) keep&=full>>(from+63-b);
        if ((w&keep)!=keep) {
            for (U j=prefix; j<table.o.size() && table.o[j]<=halo; ++j) {
                w |= fetch(p,table.o[j]);
                ++r.probes;
                if ((w&keep)==keep) break;
            }
        }
        if ((w&keep)!=keep) {
            std::fprintf(stderr,"uncovered %llu\n",from+std::countr_zero(~w&keep));
            return r;
        }
        r.hash=(r.hash^*p)*1099511628211ULL;
        r.hits+=std::popcount(w&keep);
    }
    return r;
}

int main(int argc,char** argv) {
    try {
        const bool positive = argc==5 && std::string(argv[4])=="positive";
        if (argc!=4 && !positive) throw std::invalid_argument("use dense A B threads [positive]");
        const U a=number(argv[1]), b=number(argv[2]), threads=number(argv[3]);
        if (a<100000000 || b<a || threads<1 || threads>2)
            throw std::invalid_argument("require 100000000<=A<=B and 1 or 2 threads");
        const Pairs table(b,positive);
        std::puts("first,last,word_hits,point_hits,probes,fingerprint");
        for (U x=a; x<=b;) {
            U y=std::min(b,(x/period+1)*period-1);
            if (threads==2 && y<b) {
                U z=std::min(b,y+period);
                Record second{};
                std::thread worker([&] {second=segment(table,y+1,z);});
                Record first=segment(table,x,y);
                worker.join();
                first.print();
                second.print();
                x=z+1;
            } else {
                segment(table,x,y).print();
                x=y+1;
            }
            std::fflush(stdout);
        }
        std::puts("PASS");
    } catch (const std::exception& e) {
        std::fprintf(stderr,"FAIL %s\n",e.what());
        return 1;
    }
}
