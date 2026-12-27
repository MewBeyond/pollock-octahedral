"""Boundary and arithmetic checks for the one-form certificates."""

import argparse
from copy import deepcopy
from math import gcd, isqrt
from pathlib import Path
from random import Random
from form import ABC, N0, check, coordinates, lean, lifts, smooth, solve
from audit import require


def independent(n, r):
    require(r is not None, ("search inconclusive", n))
    require(check(r), "internal check")
    u, x, y, z = r["u"], *r["xyz"]
    t = (2**r["a"])*(3**r["b"])
    idx = [u, 15*t-x, 15*t+x, 19*t-y, 19*t+y, 26*t-z, 26*t+z]
    values = [j+4*((j-1)*j*(j+1)//6) for j in idx]
    require(idx == r["indices"] and min(idx) > 0 and sum(values) == n, "independent sum")


def window():
    count = 0
    for b in range(41):
        v = 3**b
        a = 64-v.bit_length()
        for j in (0, 1, 15, 80, 1024):
            t = v << (a+j)
            for side in (46900, 50580):
                for delta in (-1, 0, 1):
                    n = side*t**3 + delta
                    if n <= N0:
                        continue
                    for w in smooth(n):
                        residues = list(lifts(n, *w))
                        require(len({u for u, _ in residues}) == 3, "distinct lifts")
                    count += 1
    print("PASS", count, "scale boundaries and lifts")


def negative():
    require(solve(N0+1, limit=0) is None, "zero search limit")
    result = solve(N0+1)
    for field in result:
        for change in (lambda x: x+1, float):
            altered = deepcopy(result)
            if type(altered[field]) is int:
                altered[field] = change(altered[field])
            else:
                altered[field][-1] = change(altered[field][-1])
            try:
                check(altered)
            except ValueError:
                continue
            raise AssertionError(("accepted alteration", field))
    print("PASS bounded failure, altered fields and nonintegers", len(result))


def samples():
    rng = Random(651647)
    count = 0
    for k in [62, 80, 100, 150, 200, 300, 401]:
        tests = [N0+1, N0+2, N0+3] if k == 62 else []
        tests += [10**k+a for a in (-1, 0, 1)]
        tests += [rng.randrange(10**k, 10**(k+1)) for _ in range(120 if k <= 100 else 20)]
        for n in tests:
            independent(n, solve(n))
            count += 1
    for v in [1, 3, 5, 13, 19, 3705]:
        m = v*(10**50+1)
        x, y, z = coordinates(m)
        require(15*x*x+19*y*y+26*z*z == m, "local factor trial")
    print("PASS", count, "seven-term certificates and six divisibility cases")


def squares():
    """Use both ends of the shift interval and large odd square factors."""
    rows = []
    for a, b, target in ((63, 0, 3000), (0, 40, 200)):
        T = 2**a*3**b
        u = 1 if a else 24*T
        for g in range(1, 3706):
            if 3705 % g:
                continue
            for t, d in ((1, 1), (g if g > 1 else 7, g)):
                k = isqrt(target*T*T//(g*t))//d
                while k and gcd(k, 7410) != 1:
                    k -= 1
                s = d*k
                m = g*t*s*s
                require(gcd(m, 3705) == g and gcd(s, 7410) == d and s > 10**15, (g, t, s))
                v = coordinates(m)
                require(v is not None, ("square factor search", g, t, s))
                ix = [u]+[c*T+j*x for c, x in zip(ABC, v, strict=True) for j in (-1, 1)]
                terms = [(2*i**3+i)//3 for i in ix]
                n = sum(terms)
                row = dict(n=n, a=a, b=b, T=T, u=u, m=m, xyz=list(v), indices=ix, terms=terms)
                independent(n, row)
                rows.append(row)
    require(len({v["n"] for v in rows}) == 64, "distinct square factor tests")
    for i, a in enumerate(ABC):
        r = 10**30+1
        expected = tuple(r if j == i else 0 for j in range(3))
        require(coordinates(a*r*r, 1) == expected, "single coordinate")
    print("PASS 64 large square factors and the three axes")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="write the 64 square-factor cases for kernel checking")
    args = parser.parse_args()
    window()
    negative()
    samples()
    tests = squares()
    if args.lean:
        with args.lean.open("x", encoding="utf-8", newline="\n") as f:
            f.write("import Pollock.Certificates\nopen Pollock\n\n"+"\n".join(map(lean, tests)))
