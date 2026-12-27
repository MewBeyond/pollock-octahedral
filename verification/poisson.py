"""Independent arithmetic for the four simultaneous explicit-formula bounds.

No numerical L-values or individual eigenvalues enter these checks. Python
integers, exact fractions and outward-rounded elementary functions suffice.
"""
from fractions import Fraction as Q
from functools import cache
from math import isqrt

from constants import PI, S, frac, interval, log, primes, require, root

SPECIAL = (3, 5, 13, 19)
NODES = (-2, -1, 0, 2)
LOGS = {
    3:  (2710, 1265, 694, 350),
    5:  (2070, 1165, 694, 350),
    13: (1420, 995, 694, 350),
    19: (1270, 945, 694, 350),
}


@cache
def exponent(n):
    return (n**4096).bit_length()-1


def ratios(n, x):
    lo = Q(exponent(n), exponent(x)+1)
    hi = min(Q(1), Q(exponent(n)+1, exponent(x)))
    actual = log(n)/log(x)
    require(0 < lo <= Q(actual.lo, S) <= Q(actual.hi, S) <= hi <= 1, "log ratio")
    return lo, hi


def beta(z, upper):
    # Expand the normalized beta integral with 1/(1+t) as a geometric
    # series in (1-t)/2. Bound the remaining integral by its total mass.
    total, weight = Q(0), Q(1)
    for i in range(1, 13):
        total += weight/2
        weight *= Q(i, 2)/(z+i)
    return total + upper*weight


def central(n, k, x):
    if n >= x:
        return Q(0), Q(0)
    a, b = ratios(n, x)
    r = isqrt(n*10**16)
    lo = (1-b)*(beta(b, 0)+a/(2-a)*beta(2-a, 0))*10**8/(k*(r+1))
    hi = (1-a)*(beta(a, 1)+b/(2-b)*beta(2-b, 1))*10**8/(k*r)
    require(0 <= lo <= hi, "central interval")
    return lo, hi


def reciprocal(n, k):
    a, b = ratios(n, 1600)

    def part(u, v):
        return 1+u/(1+u)/20-Q(n, 1600)*(v/(2-v)+v/(3-v)/20)

    lo = max(Q(0), part(a, b))/(n*k)
    hi = (part(b, a)+Q(1, 400))/(n*k)
    require(0 <= lo <= hi, "edge interval")
    return lo, hi


def quadratic(v, c):
    # Supremum on [-2,2], also valid at c=0.
    r = min(Q(2), abs(v)/(2*c)) if c else Q(2)
    return abs(v)*r-c*r*r


def ramified(p, a, c):
    require(c > 0, "bad prime quadratic")
    rho = 2*root(p)/(p+1)
    levels = LOGS[p]
    for r, cost in zip(NODES, levels):
        require(log(2/(1+rho*r/2)) < frac(cost, 1000), "chord endpoint")
    bounds = []
    for u, v, f, g in zip(NODES, NODES[1:], levels, levels[1:]):
        w = Q(g-f, 1000*(v-u))
        bounds.append(Q(f, 1000)-u*w+c+(w+a)**2/(4*c))
    return max(bounds)


def millionths(q):
    t = q*10**6
    return max(0, -((-t.numerator)//t.denominator))


def allowances():
    total, stein, tame, count = 0, 0, 0, 0
    saved, extra = {}, {}
    for p in primes(1599):
        k, n = 1, p
        val, bad = 0, 0
        while n < 1600:
            count += 1
            a, a1 = central(n, k, 121)
            b, b1 = central(n, k, 900)
            c, c1 = reciprocal(n, k)
            if p == 2:
                stein += millionths(a1*10**8/isqrt(n*10**16))
                if k % 2:
                    tame += millionths(c1)
            else:
                budget = max(c*(1-2*e)+quadratic(a+e*b, c) for e in (-1, 1))
                val += millionths(budget+2*(a1-a+b1-b)+3*(c1-c))
                if p in SPECIAL:
                    v = ramified(p, a, c) if k == 1 else c+quadratic(a, c)
                    bad += millionths(v+2*(a1-a)+(c1-c))
            k, n = k+1, n*p
        total += val
        if p in SPECIAL:
            saved[p], extra[p] = val, bad

    require(stein <= 560000 and tame <= 560000, "dyadic costs")
    require(total <= 6850000, "odd prime powers")
    for p, lo, hi in zip(SPECIAL, (124, 70, 25, 18), (120, 98, 93, 93)):
        require(saved[p] >= lo*10000 and extra[p] <= hi*10000, "replacement")
    print("Prime powers", count, "odd budget in millionths", total)
    print("Two", stein, tame, "removed", saved, "inserted", extra)


def archimedean():
    gamma_lo = sum(frac(1, j) for j in range(1, 1001))-log(1001)
    shift = gamma_lo+log(2*PI)
    require(gamma_lo > frac(576, 1000) and shift > frac(241, 100), "gamma shift")
    require(PI**2/6 < frac(165, 100), "trigamma")
    require((frac(4, 3)**2+frac(4, 7)**2+frac(4, 7))/4 < frac(7, 10),
            "edge gamma derivative")
    r = frac(1, 40)
    require(1/(2*(1-r))+1/log(1600) < frac(2, 3), "edge integrated gamma")
    require(1/(1-r)**2-1-2*r < frac(1, 400), "edge series tail")
    c1 = 2*log(2)/log(121)
    c2 = 2*log(2)/log(900)
    r3 = 2*log(frac(40, 39))/log(1600)
    cost1 = c1*(log(14820)/2-shift)+(PI**2/6)**2/(log(121)**2)
    cost2 = -c2*shift+(PI**2/6)**2/(log(900)**2)
    require(cost1 < frac(82, 100) and cost2 < frac(-43, 100), "central costs")
    require(c2 < frac(204, 1000) and r3 < frac(7, 1000), "conductor slopes")
    require(log(14820) < frac(961, 100), "level")
    require(cost1+cost2+r3*log(14820) < frac(46, 100), "constant terms")
    require(c2+r3 < frac(211, 1000), "combined slope")
    require(log(PI**3/12) < frac(95, 100), "torus factor")
    print("Conductor slope", c2+r3, "constant", cost1+cost2+r3*log(14820))


def square_factors():
    charges = {3:6030, 5:4160, 7:3020, 11:2060, 13:1610, 17:830, 19:480}
    require(6**100 <= 5**100*3**21 and 2**100 <= 49**21, "successive ratios")
    require(sum(charges.values()) == 18190, "sum of charges")
    for p in primes(48)[1:]:
        for j in range(5):
            geom = sum(p**i for i in range(j+1))
            r = charges.get(p, 0)
            require(10**(6*r)*((j+1)*p**j)**20000 <=
                    2718281**r*geom**20000*p**(4200*j), "square part")
    print("Square-factor budget in ten-thousandths", sum(charges.values()))


def margin():
    require(log(frac(8*3*10**29, 3705)) > frac(6173, 100), "discriminant floor")
    weights = []
    for p, factor, h, z, r, a in zip(SPECIAL, (2, 3, 7, 5),
            (139, 220, 390, 322), (-4, 28, 68, 75), (60, 41, 16, 4),
            (109, 160, 256, 294)):
        require(log(p) > frac(a, 100) and 2*log(factor) < frac(h, 100), "mass")
        weights.append((h+z-r)*1000-578*a)
    require(weights == [11998, 114520, 294032, 223068], "prime corrections")
    for a in range(1, 3706):
        if 3705 % a == 0:
            loss = 1064000-289*6173 + sum(w for p, w in zip(SPECIAL, weights) if a%p == 0)
            require(loss <= -76379, "spectral margin")
    print("Logarithmic margin at most -0.76379")


def prime_scale():
    # y = 51 x / 50, x cubed = n/50580.
    xmin = 12500000000000
    require(50580*xmin**3 <= 10**44 and 47500*51**3 <= 50580*50**3, "window")
    require(8+972*50580**2 <= xmin, "field discriminant bound")
    require(20 < 13*log(10) < 30 and 1000**2*30**4 < 10**13, "logarithmic range")
    require(1/(2*PI)+frac(58, 200) < frac(1, 2) and
            1/(8*PI)+frac(3, 20) < frac(1, 5), "prime ideal coefficients")
    require(7*Q(1, 2)+2*Q(1, 5)+(Q(3, 10)+Q(133, 200))/20 < 4, "prime ideal cost")
    require(Q(1000, 51) > 12+Q(14, 20), "prime interval slack")
    require(47500-37080-342 > 4*2500 and 50580-37080 == 4*3375, "pair range")
    require(2500*xmin**2 >= 3*10**29, "odd residual")
    print("Prime-scale lower endpoint", 10**44)


if __name__ == "__main__":
    archimedean()
    allowances()
    square_factors()
    margin()
    prime_scale()
    print("PASS simultaneous explicit-formula estimates")
