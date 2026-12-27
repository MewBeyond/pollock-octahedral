// C++20. Counts are inclusive. See verification/README.md for the invariant.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>
using U = unsigned long long;
static_assert(sizeof(U) == sizeof(std::uint64_t));
using Bits = std::vector<U>;
constexpr U all = ~U(0), limit = 100000000000000ULL;
constexpr U cut = 100000000;
constexpr U period = U(1) << 30, tile = U(1) << 24, halo = 2*tile;
static_assert(period%tile == 0 && tile%64 == 0);
static U oct(U x) { return (2*x*x*x+x)/3; }
static void check(bool b, const char* msg) {
    if (!b) throw std::runtime_error(msg);
}
static U arg(const char* s) {
    U a=0;
    check(*s != 0, "empty argument");
    for (;*s;++s) {
        check(*s>='0' && *s<='9', "expected unsigned decimal");
        a=a*10+(*s-'0');
        check(a<=limit, "limit exceeded");
    }
    return a;
}
static Bits terms(U b, bool positive=false) {
    Bits o;
    for (U i=positive?1:0;oct(i)<=b;++i) o.push_back(oct(i));
    return o;
}
static U low(U n) { return n==64 ? all : (U(1)<<n)-1; }
static U mask(U i, U a, U b) { // [64i,64i+63] intersect [a,b]
    U start=i*64;
    return low(std::min<U>(64,b-start+1)) & ~low(a>start ? a-start : 0);
}
static U mix(U h, U w) { return (h^w)*1099511628211ULL; }
static void put(Bits& f, U n) { f[n>>6] |= U(1)<<(n&63); }
// One zero sentinel before f[0]. Return word i of (f << d).
static inline U shifted(const U* f, U i, U d) {
    if (i < (d>>6)) return 0;
    const U* p=f+(i-(d>>6));
    unsigned r=unsigned(d&63);
    return r ? (*p<<r)|(p[-1]>>(64-r)) : *p;
}
static Bits extend(const Bits& b, const Bits& o, U end) {
    Bits out(end/64+2);
    for (U i=0;i<=end/64;++i) {
        U w=0;
        for (U d:o) {
            if (d/64>i || w==all) break;
            w |= shifted(b.data()+1,i,d);
        }
        out[i+1]=w & mask(i,0,end);
    }
    return out;
}
static void small(U end) {
    check(end<=cut,"small mode limited to 100000000");
    const auto o=terms(end);
    Bits b(end/64+2);
    // All ordered triples up to symmetry, including zero padding.
    for (U z:o) for (U y:o) {
        if (y>z || z+y>end) break;
        for (U x:o) {
            if (x>y || x+y+z>end) break;
            put(b,x+y+z+64);
        }
    }
    for (int k=3;k<=7;k++) {
        U gaps=0,last=0,h=14695981039346656037ULL;
        Bits holes;
        for (U i=0;i<=end/64;++i) {
            h=mix(h,b[i+1]);
            U w=~b[i+1]&mask(i,0,end);
            if (w) last=i*64+63-std::countl_zero(w);
            gaps+=std::popcount(w);
            if (k>=5 && end==cut && gaps<500)
                while (w) { holes.push_back(i*64+std::countr_zero(w)); w&=w-1; }
        }
        std::printf("k=%d end=%llu missing=%llu last=%llu fingerprint=%016llx\n",k,end,gaps,last,h);
        if (!holes.empty() && gaps==holes.size()) {
            std::printf("holes%d",k);
            for (U n:holes) std::printf(" %llu",n);
            std::puts("");
        }
        if (end==cut) {
            if (k==4) check(last==65285683,"unexpected last 4-gap");
            if (k==5) check(gaps==180 && last==11579,"unexpected 5-gaps");
            if (k==6) check(gaps==12 && last==309,"unexpected 6-gaps");
            if (k==7) check(!gaps,"7-gap");
        }
        if (k!=7) b=extend(b,o,end);
    }
    std::puts("PASS");
}
struct Sieve {
    Bits o, pairs;
    Sieve(U b,bool positive):o(terms(b,positive)) {
        pairs.reserve(o.size()*(o.size()+1)/2);
        for (U y:o) for (U x:o) {
            if (x>y || x+y>b) break;
            pairs.push_back(x+y);
        }
        std::sort(pairs.begin(),pairs.end());
        pairs.erase(std::unique(pairs.begin(),pairs.end()),pairs.end());
    }
    // A subset suffices. Keep a+b+c with c >= a+b.
    void triples(Bits& storage, U origin, U end) const {
        for (U x=origin;x<=end;x+=tile) {
            U y=std::min(end+1,x+tile);
            U* base=storage.data()+1+(x-origin)/64;
            for (auto it=std::lower_bound(o.begin(),o.end(),(x+1)/2);it!=o.end() && *it<y;++it) {
                U c=*it;
                U lo=x>c?x-c:0, hi=std::min(y-c,c+1);
                auto p=std::lower_bound(pairs.begin(),pairs.end(),lo);
                auto q=std::lower_bound(p,pairs.end(),hi);
                for (;p!=q;++p) {
                    U v=(*p+c)-x;
                    base[v>>6] |= U(1)<<(v&63);
                }
            }
        }
    }
    bool fallback(U n) const {
        for (U d:o) {
            if (d>n/4) break;
            for (U c:o) {
                if (c<d) continue;
                if (c>(n-d)/3) break;
                if (std::binary_search(pairs.begin(),pairs.end(),n-d-c)) return true;
            }
        }
        return false;
    }
    void run(U a,U b) const {
        U origin=(a/64)*64;
        origin=origin>halo?origin-halo:0;
        Bits f((b-origin)/64+2);
        triples(f,origin,b);
        U h=14695981039346656037ULL, extra=0, inspected=0,covered=0;
        for (U i=(a-origin)/64;i<=(b-origin)/64;++i) {
            U need=mask(i,a-origin,b-origin);
            U w=0;
            for (U d:o) {
                if (d>halo || d/64>i || (w&need)==need) break;
                w |= shifted(f.data()+1,i,d);
                ++inspected;
            }
            h=mix(h,f[i+1]);
            covered+=std::popcount(w&need);
            for (U m=(~w)&need;m;m&=m-1) {
                U n=origin+64*i+std::countr_zero(m);
                if (!fallback(n)) {
                    std::fprintf(stderr,"NOT REPRESENTED %llu\n",n);
                    throw std::runtime_error("four-sum gap");
                }
                ++extra;
            }
        }
        check(covered+extra==b-a+1,"word coverage");
        std::printf("%llu,%llu,%llu,%llu,%llu,%016llx\n",a,b,covered,extra,inspected,h);
        std::fflush(stdout);
    }
};
int main(int argc,char** argv) {
    try {
        if (argc==3 && !std::strcmp(argv[1],"small")) { small(arg(argv[2])); return 0; }
        bool pos=argc==4 && !std::strcmp(argv[1],"positive");
        check(argc==4 && (pos || !std::strcmp(argv[1],"range")),"use small B, range A B or positive A B");
        U a=arg(argv[2]),b=arg(argv[3]);
        check(a<=b,"empty range");
        Sieve sieve(b,pos);
        std::puts("first,last,word_hits,point_hits,probes,fingerprint");
        for (U x=a;x<=b;) {
            U y=std::min(b,(x/period+1)*period-1);
            sieve.run(x,y); x=y+1;
        }
        std::puts("PASS");
    } catch (const std::exception& e) {
        std::fprintf(stderr,"FAIL %s\n",e.what()); return 1;
    }
}
