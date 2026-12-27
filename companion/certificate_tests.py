"""Cross-check the rescalings and individual seven-term certificates."""
import argparse
from functools import cache
import json
from math import gcd
from pathlib import Path
from random import Random

from certificate import data, lean, scales, shapes, verify, write_lean
from digits import lifts
from profiles import OMIT, forms, require, table_one, tables


def value(i):
    # Two consecutive square pyramidal numbers.
    return i*(i+1)*(2*i+1)//6 + (i-1)*i*(2*i-1)//6


@cache
def usable(g, h):
    f = tuple(h*a for a in g)
    return (bool(lifts(2, 8, f)) and bool(lifts(3, 5, f))
            and any(r >= 5 for r in lifts(5, 1, f)))


def inventory():
    pool = set(forms())
    factors = {2**i*3**j for i in range(9) for j in range(6)}
    full, reduced, count = set(), set(), 0
    for f, routes in shapes():
        require(gcd(*f) == 1 and 0 < f[0] and f[2] <= min(360, 16*f[0]), f)
        for h, g, k, c in routes:
            require(g in pool and h in factors and sorted(k) == list(f), (g, h, k))
            require(min(c) > 0 and tuple(k[i]*c[i]**2 for i in range(3)) ==
                    tuple(h*a for a in g), (h, g, k, c))
            count += 1
            if usable(g, h):
                full.add(f)
                if g not in OMIT:
                    reduced.add(f)
    require((len(shapes()), count) == (1255, 94384), 'rescalings')
    for short, keep, size in ((False, full, 1226), (True, reduced, 1155)):
        require(len(keep) == size and keep == set(tables(short)[1]), 'filtered list')
    print('PASS', count, 'rescalings of', len(shapes()), 'shapes, both filtered lists')


def shifts():
    # Find the entire solution set by direct enumeration for the small scales.
    count = 0
    for n in (2**100, 2**100+1, 2**100+17):
        for t, roots, _ in scales(n):
            if t > 72:
                continue
            for f in ((1, 1, 1), (2, 3, 5), (5, 8, 40)):
                r = n-2*sum(value(t*a) for a in f)
                expected = {u for u in range(12*t) if (value(u)-r) % (4*t) == 0}
                actual = {(x-2*t*sum(f)) % (12*t) for x in roots}
                require(len(expected) == 3 and expected == actual, (n, f, t))
                count += 1
    require(count > 0, 'no small scales')
    print('PASS', count, 'complete shifted residue sets')


def examples():
    answers = []
    # Start with explicit indices for each Table I entry.
    t, u, xyz = 2**35+1, 3, (1, 2, 3)
    for g in table_one():
        b = sum(a*x*x for a, x in zip(g, xyz, strict=True))
        n = value(u)+sum(value(t*a+sign*x) for a, x in zip(g, xyz) for sign in (-1, 1))
        s = dict(n=n, f=g, k=g, g=g, c=(1, 1, 1), t=t, h=1, u=u, b=b)
        verify(s)
        require('Table.seven' in lean(s), g)
        answers.append(s)
    rng = Random(8436)
    seq = [1, 17, 250, 251, 2**100-1, 2**100, 2**100+2, 10**250+137,
           185663897915887419770187330982843479761424499]
    seq.extend(46900*2**189+d for d in (-1, 0, 1))
    seq.extend(rng.randrange(2**100, 2**240) for _ in range(128))
    for n in seq:
        s = data(n)
        loaded = json.loads(json.dumps(s))
        require(loaded['n'] == n and lean(loaded) == lean(s), n)
        if n >= 2**100:
            verify(loaded)
        answers.append(loaded)
    require(len(answers) == 242, 'example count')
    print('PASS 102 explicit index tests and', len(seq), 'proof generation tests')
    return answers


def negative():
    s = dict(n=7, f=[1]*3, k=[1]*3, g=[1]*3, c=[1]*3, t=1, u=1, h=1, b=0)
    verify(s)
    bad = [dict(s, n=9, f=[1]*4, k=[1]*4), dict(s, n=5, f=[1]*2, k=[1]*2),
           dict(s, c=[1, 1, True]), dict(s, g=[1.0]*3), dict(s, h=True),
           dict(s, b=0.0), dict(s, t=0), dict(s, u=-1), dict(s, c=[2, 1, 1]),
           dict(s, n=8), dict(s, n=11, b=1), dict(s, n=199, t=3, b=7), {}]
    for case in bad:
        try:
            verify(case)
        except ValueError:
            continue
        raise AssertionError(('invalid certificate accepted', case))
    print('PASS', len(bad), 'rejections including the three-square obstruction')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, help='write the 242 examples for kernel checking')
    args = parser.parse_args()
    negative()
    shifts()
    samples = examples()
    inventory()
    if args.lean:
        write_lean(args.lean, samples)
