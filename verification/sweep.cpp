// C++20 independent segment check. The triple layer is constructed from
// consecutive first differences and two monotone bounds on the smallest term.
// There is no table of pair sums. Input: first last first_index initial_probes.
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <vector>

using I = std::uint64_t;
using Wide = __uint128_t;
using Table = std::vector<I>;
constexpr I period = I(1)<<30;
constexpr I back = I(1)<<25;

static void require(bool ok) {
    if (!ok) {
        std::fprintf(stderr,"invalid segment, state or uncovered bit\n");
        std::exit(1);
    }
}

static I natural(std::string_view s) {
    I n = 0;
    auto result = std::from_chars(s.begin(),s.end(),n);
    require(result.ec == std::errc{} && result.ptr == s.end());
    return n;
}

static Table generate(I end) {
    Table t{0};
    for (I i=1; ; ++i) {
        I v = t.back()+1+2*i*(i-1);
        if (v>end) break;
        t.push_back(v);
    }
    return t;
}

// origin <= x+y+z <= end with x <= y and x+y <= z, in term values.
// For each z, as y increases both insertion points move only to the left.
static Table layer(const Table& terms, I origin, I end, I start) {
    Table bits((end-origin)/64+1);
    for (I z : terms) {
        if (z==0 || z+z<origin) continue;
        I low = std::max(origin,z)-z, high = std::min(end-z,z);
        I left=terms.size(), right=terms.size();
        for (I j=start; j<terms.size(); ++j) {
            const I y=terms[j];
            if (y>high) break;
            if (2*y<low) continue;
            while (left>start && terms[left-1]+y>=low) --left;
            while (right>start && terms[right-1]+y>high) --right;
            const I stop=std::min(j+1,right);
            for (I i=left; i<stop; ++i) {
                const I m = terms[i]+y+z-origin;
                require(m<=end-origin);
                bits[m/64] |= I(1)<<(m%64);
            }
        }
    }
    return bits;
}

int main(int argc, char** argv) {
    require(argc==5);
    I a=natural(argv[1]), b=natural(argv[2]);
    I start=natural(argv[3]), first=natural(argv[4]);
    require(65285683<=a && a<=b && b<=100000000000000ULL && a/period==b/period);
    require(start<=1 && (first==1 || first==26));
    const Table t=generate(b);
    require(t.size()>370 && t[369]<=back && t[370]>back);
    I base=64*(a/64)-back;
    const Table s=layer(t,base,b,start);
    I hash=14695981039346656037ULL, probes=0, hits=0, extra=0;
    for (I i=back/64; i<s.size(); ++i) {
        I k=base+64*i;
        I l=std::max(a,k)-k, h=std::min(b,k+63)-k;
        I mask=I((Wide(1)<<(h+1))-(Wide(1)<<l));
        I covered=0;
        for (I r=start; r<=369; ++r) {
            I j=i-t[r]/64;
            require(j>0);
            const Wide pair=(Wide(s[j])<<64)+s[j-1];
            covered|=I(pair>>(64-t[r]%64));
            ++probes;
            if (r+1-start>=first && (mask & ~covered)==0) break;
        }
        hash=(hash^s[i])*1099511628211ULL;
        hits+=std::popcount(covered & mask);
        I missed=mask & ~covered;
        if (missed) {
            require(std::has_single_bit(missed) && k+std::countr_zero(missed)==172398398);
            require(t.size()>501 && t[14]+t[379]+t[428]+t[501]==172398398);
            ++extra;
        }
    }
    require(hits+extra==b-a+1);
    std::printf("%llu,%llu,%llu,%llu,%llu,%016llx\n",
                (unsigned long long)a,(unsigned long long)b,(unsigned long long)hits,
                (unsigned long long)extra,(unsigned long long)probes,(unsigned long long)hash);
}
