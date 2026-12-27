"""Independent checks of the weighted Hecke-moment refinement.

Count directly in the three pure Hurwitz coordinates. This enumeration
does not loop over the three orthogonal dot products used by the kernel.
All numerical inequalities use integers or outward-rounded intervals.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, isqrt, prod

from constants import exp, frac, log, primes, require
from even import classes, levels
from poisson import SPECIAL, central, reciprocal

AXES = ((17, 13, 6), (-5, 13, -14), (-10, 8, 11))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


@cache
def local(r, k, n):
    """All residue vectors satisfying the edge and norm conditions."""
    line = next(row for row in AXES if dot(row, row) % r == 0)
    require(line[2] % r, "choice of isotropic line")
    found = [set() for _ in range(r)]
    for x, y in product(range(r), repeat=2):
        z = -(line[0]*x + line[1]*y)*pow(line[2], -1, r) % r
        v = (x, y, z)
        if dot(v, v) % r != n:
            continue
        if not k and any(dot(row, v) % r for row in AXES):
            continue
        found[z].add((x, y))
    return found


def quaternions(A, p):
    """Projective count for index p^2, including the stationary sublattice."""
    ps = [r for r in SPECIAL if not A % r]
    require(gcd(p, 2*A) == 1 and prod(ps) == A, "walk input")
    answer = 0
    lift = {r: (A//r) * pow(A//r, -1, r) for r in ps}
    for k in range(1, 2*A+1):
        if 2*A % k:
            continue
        m = 4*k*p*p
        for t in range(0, isqrt(m)+1, gcd(k, A)):
            n = m-t*t
            constraints = {r: local(r, k % r, n % r) for r in ps}
            upper = isqrt(n)
            for z in range(-upper + (upper+t) % 2, upper+1, 2):
                residual = n-z*z
                xmax = isqrt(residual)
                for pairs in product(*(constraints[r][z % r] for r in ps)):
                    base = sum(lift[r]*v[0] for r, v in zip(ps, pairs)) % A
                    start = -xmax + (base+xmax) % A
                    for x in range(start, xmax+1, A):
                        if (x-t) % 2:
                            continue
                        y0 = isqrt(residual-x*x)
                        if y0*y0 != residual-x*x or (y0-t) % 2:
                            continue
                        for y in {y0, -y0}:
                            if not all(y % r == v[1] for r, v in zip(ps, pairs)):
                                continue
                            require(t*t+x*x+y*y+z*z == m, "norm")
                            answer += 1 + int(t > 0)
    require(answer % 2 == 0, "projective sign")
    return answer // 2


def walks():
    computed = {}
    for A in levels():
        gamma = quaternions(A, 1)
        computed[A] = gamma
        H0 = prod((r+1)//2 for r in SPECIAL if A % r == 0)
        H = H0//(2 if not A % 19 else 1)
        total = Q(H0*gamma, 24)-1
        d = classes(A)[0]-1
        require(0 <= d < H and total >= 0, "dimension")
        if A == 3705:
            require((gamma, total, d) == (4, 69, 23), "full level")
            continue
        cap = d if A % 247 == 0 else H-1
        gain = (55 if not A % 5 else 40) if not A % 247 else (6 if not A % 5 else 2)
        require(gain*cap*total <= H*H, "mass times dimension")
        cost = -309128 + sum(w for r, w in zip(SPECIAL, (30648, 139420, 311732, 246968))
                             if A % r == 0)
        require(log(gain) > frac(cost, 100000), "all other levels")
    print("Target stabilizers", computed)
    for p, answer in ((7, 20), (11, 12), (17, 20)):
        n = quaternions(3705, p)
        require(n == answer, "walk count")
        second = (Q(35, 2)*(n+4*p)-(p+1)**2)/p
        if p == 7:
            require(max(second/4, (2*second+69)/9) <= Q(47, 100)*69, "prime seven")
        else:
            require(second/4 <= Q(28, 100)*69, "first powers")
        print("Prime", p, "projective count", n, "weighted second moment", second)


def band():
    ps = [p for p in primes(499) if p > 121]
    B = W = 0
    for p in ps:
        b = central(p, 1, 900)[0]
        c = reciprocal(p, 1)[0]
        require(0 < b < 4*c and (p+1)**2 <= 23**2*p, "band")
        B += (10**6*b/2)//1
        W += -((-10**6*c)//1)
    require(B >= 415000 and W <= 227000, "band weights")
    require(Q(655,1000)*69 + 23*Q(227,1000) <= 51, "first moment")
    require(exp(frac(29,100))*51 < 69, "uncharged")
    require(exp(frac(89,100))*frac(28,100) < 1, "minor")
    require(exp(frac(60,100))*frac(47,100) < 1, "major")
    # Expand (1.07-t)(1+4t^2)-1 by a sum of nonnegative terms.
    for t in (Q(0), Q(1), Q(2), Q(3)):
        remainder = (Q(107,100)-t)*(1+4*t*t)-1
        require(remainder == 4*(Q(3,4)-t)*(t-Q(15,100))**2 +
                Q(8,100)*(t-Q(1,16))**2 + Q(7,3200),
                "cubic remainder")
    for p, start in ((7, 4), (11, 2), (17, 2)):
        for j in range(start, 5):
            require(((j+1)*p**j)**100 <= sum(p**u for u in range(j+1))**100 * p**(21*j),
                    "inactive powers")
    print("Band", len(ps), "B, W in millionths", B, W)


def whole():
    require(log(frac(2*10**20, 3705)) > frac(3852,100), "discriminant")
    require(frac(821,100) < log(3705) < frac(822,100), "log level")
    require(log(69*23) < frac(737,100), "row norm")
    c = 737000+95000+46000+24100+685000-94500-289*5494-150*68+129300
    require(c < 29000, "full-level margin")
    require(-438600+289*(4300-3852) == -309128, "other levels")
    print("Full-level logarithmic cost in units of 1/100000", c)


def prime():
    x0 = 480000000
    h = Q(33, 4000)
    require(50580*x0**3 <= 56*10**29, "starting point")
    require(1/(1-2*h) <= Q(1017,1000), "width")
    require(48080 * 1017**3 <= 50580 * 1000**3, "lower cubic window")
    require((48080-46296)*x0*x0 >= 48+4*10**20, "residual floor")
    require(21900**2 <= x0 and log(x0) < 20 and 1017*x0 <= 1000*790**3, "sixth root")
    require(8+972*50580**2 <= 25*10**11 and log(25*10**11) < 29, "field discriminant")
    require(sum(Q(2, 2*j+1) for j in range(129)) <= Q(15,2) and 128*h > 1, "gamma")
    require(17+4*h <= 18 and 21900*h - 149 - 18 > 10, "tent lower bound")
    require(2*(149+790*21) < 2*21900, "tent upper bound")
    require(56*10**29 < 5743135375240498142992904298156, "kernel overlap")


if __name__ == "__main__":
    walks()
    band()
    whole()
    prime()
    print("PASS Hecke moments and tent estimates")
