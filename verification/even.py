"""Certify constants for the full dyadic group with exact rational intervals.

Run poisson.py as well. This file reuses its independent weight intervals.
No newform coefficients or estimates of L-values are imported.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod

from constants import PI, frac, log, require
from poisson import (SPECIAL, central, millionths,
                     quadratic, ramified, reciprocal)


def levels():
    return [a for a in range(1, 3706) if 3705 % a == 0]


@cache
def coordinates(n, parity):
    # Enumerate doubled pure coordinates with given parity, keeping signs.
    lim = isqrt(n)
    vals = [i*i for i in range(-lim, lim+1) if i % 2 == parity]
    ways = Counter(vals)
    return sum(ways[n-x-y] for x in vals for y in vals)


def classes(a):
    ps = [p for p in SPECIAL if a%p == 0]
    w = 2**len(ps)
    tally = Counter()
    for k in range(1, 2*a+1):
        if (2*a)%k:
            continue
        # Primitive norm k. The projective sign is removed by taking
        # nonnegative trace and halving the trace-zero count.
        for tr in range(1+isqrt(4*k)):
            quotient, mod = divmod(tr*tr, k)
            if mod:
                continue
            count = coordinates(4*k-tr*tr, tr % 2)
            if not tr:
                require(count%2 == 0, "projective sign")
                count //= 2
            if quotient == 4:
                require(k == 1 and tr == 2 and count == 1, "identity")
                count *= prod(p+1 for p in ps)
            else:
                for p in ps:
                    if k % p == 0:
                        # A norm-p matrix fixes a unique unoriented edge
                        # at the base vertex if and only if trace is zero mod p.
                        count *= int(tr%p == 0)
                    else:
                        count *= sum((x*x-tr*x+k)%p == 0 for x in range(p))
            tally[quotient] += count
    total = sum(tally.values())
    require(total%(24*w) == 0, "class number integrality")
    return total//(24*w), tuple(tally[j] for j in (4, 0, 1, 2, 3))


def finite_group():
    for p, ratio in ((5, 1), (19, 2)):
        require(all(((x+y)**2-ratio*x*y)%p for x in range(1, p) for y in range(1, p)),
                "forbidden torsion")
    results = {}
    for a in levels():
        h, parts = classes(a)
        ps = [p for p in SPECIAL if a%p == 0]
        H = prod((p+1)//2 for p in ps)//(2 if 19 in ps else 1)
        gain = (26 if 5 in ps else 7) if a%247 == 0 else (3 if 5 in ps else 1)
        require(0 < h <= H and gain*(h-1) <= H*(3 if 5 in ps else 1), "dimension")
        if a%247 == 0:
            require(h == {247: 6, 741: 11, 1235: 13, 3705: 24}[a], "trace calculation")
            print("A", a, "classes", h, "contributions", parts)
        results[a] = gain
    return results


def data(p, k):
    n = p**k
    a, u = central(n, k, 121)
    b, v = central(n, k, 900)
    c, w = reciprocal(n, k)
    error = 2*(u-a+v-b)+3*(w-c)
    good = max(c*(1-2*e)+quadratic(a+e*b, c) for e in (-1, 1)) + error
    defect = 2*(u-a)+w-c
    return a, b, c, error, good, defect


def small_primes():
    for p, discount, gain1, gain2 in ((3, 50, 53, 61), (5, 25, 30, 26), (7, 14, 18, 14),
                                            (11, Q(55,10), Q(58,10), Q(58,10))):
        a, b, c, err1, g1, _ = data(p, 1)
        d, e, f, err2, g2, _ = data(p, 2)
        require(discount <= min(gain1, gain2), "retained saving")
        total = sum(millionths(data(p, k)[4]) for k in range(1, 11) if p**k < 1600)
        require(total >= {3:1240000, 5:700000, 7:480000, 11:306000}[p], "small prime allowance")
        for s in (0, 1):
            direct = c*(1-2*s)+quadratic(a+s*b, c)+err1
            require(direct+Q(gain1, 100) <= g1, "direct sign")
        require(c > d+e, "paired concavity")
        joint = 3*c-f-2*(d+e)+quadratic(a-b, c-d-e)+err1+err2
        require(joint+Q(gain2, 100) <= g1+g2, "coupled sign")

    a, _, c, _, _, e1 = data(3, 1)
    d, _, f, _, _, e2 = data(3, 2)
    gross = ramified(3, a, c)+f+quadratic(d, f)
    chords = []
    nodes = (-2, Q(-7, 4), -1, 0, 2)
    logs = (2704, 2112, 1265, 694, 350)
    require(log(frac(20000,1339)) < frac(2704,1000), "left at three")
    require(log(frac(160000,19373)) < frac(2112,1000), "inside at three")
    require(4*10000**2*3 <= 16*8661**2, "root bound")
    for j, h in enumerate((2, 0, -Q(3, 2), -1)):
        x, y = nodes[j:j+2]
        F, G = logs[j:j+2]
        slope = Q(G-F, 1000*(y-x))
        offset = d-2*f*h
        require(c > offset, "tangent curvature")
        # Compute the extremum by direct substitution of the critical point.
        t = (a+slope)/(2*(c-offset))
        cost = Q(F, 1000)+slope*(t-x)+a*t-c*(t*t-1)+offset*(t*t-2)+f*(1+h*h)
        chords.append(cost)
    require(max(chords)+Q(308, 1000) <= gross, "spherical three")
    print("Spherical 3, paired saving in millionths at least", (gross-max(chords))*10**6//1)
    require(e1 >= 0 and e2 >= 0, "defect signs")


def steinberg():
    def term(p, k):
        n = p**k
        return central(n, k, 121)[1]*10**8/isqrt(n*10**16)

    total = sum(millionths(term(2, k)-reciprocal(2**k, k)[0]/2**k) for k in range(1, 11))
    require(total <= 241000, "dyadic adjoint")
    print("Steinberg at two in millionths", total)
    for p, hi, lo, bound in zip(SPECIAL, (288,471,614,640), (981,876,768,745), (73,74,73,73)):
        require(log(frac(2*(p-1), p)) < frac(hi, 1000), "positive sign")
        require(log(frac(2*(p+1), p)) < frac(lo, 1000), "negative sign")
        v = isqrt(10**6//p)
        require(v*v*p <= 10**6 <= (v+1)**2*p, "reciprocal square root")
        a, u = central(p, 1, 121)
        c = reciprocal(p, 1)[0]
        first = max((hi+(v+1)*u)/1000, (lo-a*v)/1000)-c/p
        charge = millionths(first) + sum(millionths(term(p,k)) for k in range(2,11) if p**k < 1600)
        require(charge <= 10000*bound, "Steinberg local budget")
        z = g = 0
        for k in range(1, 7):
            if p**k >= 1600:
                break
            a, _, c, _, ordinary, err = data(p, k)
            g += millionths(ordinary)
            z += millionths((ramified(p, a, c) if k == 1 else c+quadratic(a, c))+err)
        require(g >= {3:1247000, 5:701000, 13:257000, 19:182000}[p], "ordinary total")
        require(z <= {3:1197000, 5:980000, 13:930000, 19:930000}[p], "spherical total")
        spherical = z - (308000 if p == 3 else 0)
        require(frac(spherical,10**6)-frac(15,100)*log(p) < frac(bound,100), "level saving")
        print("Steinberg", p, "in millionths", charge)


def margin(gains):
    require(log(2)/log(121)+2*log(frac(40,39))/log(1600) > frac(15,100), "level slope")
    require(log(7410) > frac(890,100), "level baseline")
    require(log(frac(2*9*10**21,3705)) > 43, "discriminant floor")
    base = (950+460+241+6850-945+1820)*100-15*890*10-289*4300
    require(base == -438600, "base")
    coeff = []
    for p, current, rent, old, mass, square, size in zip(SPECIAL, (730,740,730,730),
            (500,250,0,0), (1247,701,257,182), (1390,2200,3900,3220), (600,410,160,40), (109,160,256,294)):
        coeff.append((mass+current+rent-old-square)*100-428*size)
    require(coeff == [30648,139420,311732,246968], "coefficients")
    lower = {1:0, 3:109, 7:194, 26:325}
    worst = None
    for a, g in gains.items():
        require(g == 1 or log(g) > frac(lower[g],100), "logarithm of saving")
        cost = base+sum(c for p,c in zip(SPECIAL, coeff) if a%p == 0)-1000*lower[g]
        require(cost <= -34832, "negative margin")
        worst = max(worst or (cost,a), (cost,a))
    require(worst == (-34832, 3705), "maximizer")
    print("Worst level", worst[1], "logarithmic upper bound -0.34832")


def interval_check():
    x0 = 6400000000
    require(50580*x0**3 <= 135*10**32 and 47240*1023**3 < 50580*1000**3, "scale")
    require(frac(225,10) < log(x0) < frac(226,10) and log(frac(225,10)) > 3, "log domain")
    require(156*Q(226,10)**2 <= isqrt(x0), "square root domination")
    require(8+972*50580**2 < 25*10**11 and log(25*10**11) < 29, "discriminant")
    require(1/(2*PI)+(frac(58,10)-3/PI)/frac(225,10) < frac(376,1000), "first coefficient")
    require(1/(8*PI) < frac(4,100) and 3/(2*PI) > frac(475,1000), "second coefficient")
    require(Q(376,1000)*Q(73,10)+4*Q(4,100)+(4*Q(2525,1000)+3*Q(9,10))/Q(225,10)
            < Q(348,100), "combined error")
    require(156*Q(23,1023) > Q(348,100)+Q(16,2000), "prime slack")
    for m in range(0,8,2):
        for u in range(8):
            step = 3*(12*u*u+2) % 8
            require(any((m-j*step)%8 in (2,4) for j in range(3)), "residual selection")
    require((47240-37080-9216-4*230)*x0**2 >= 48 and 230*x0**2 >= 9*10**21,
            "residual floor")
    print("Even-residual starting point", 135*10**32)


if __name__ == "__main__":
    gains = finite_group()
    interval_check()
    small_primes()
    steinberg()
    margin(gains)
    print("PASS even residual and full dyadic stabilizer")
