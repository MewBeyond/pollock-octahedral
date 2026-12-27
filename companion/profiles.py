"""Independent arithmetic for Jones-Pall profiles, using integer convolution."""

from functools import cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def require(test, detail):
    if not test:
        raise ValueError(detail)


OMIT = {(1, 1, 16), (1, 2, 32), (1, 3, 36), (1, 4, 16), (1, 4, 36),
        (1, 5, 25), (1, 6, 16), (1, 8, 32), (1, 8, 64), (1, 16, 16),
        (1, 16, 24), (1, 48, 144), (2, 3, 48), (3, 8, 48)}


def table_one():
    """Expand the parametrized families on page 190, Table I."""
    triples = []

    def add(*args):
        triples.append(tuple(sorted(args)))

    for r in (1, 2, 3, 4, 5, 8):
        add(1, r, r*r)
    for r in (2, 3, 4, 5, 6, 8, 9, 12, 16, 21, 24):
        add(1, 1, r)
        add(1, r, r)
    for r in (3, 5):
        add(1, 2, r)
        add(2, r, 2*r)
    for r in (6, 8, 10, 16):
        add(1, 2, r)
        add(1, r//2, r)
    for r in (4, 10):
        add(1, 3, r)
        add(3, r, 3*r)
    for r in (12, 18, 30, 36):
        add(1, 3, r)
        add(1, r//3, r)
    for t in ((1, 4, 6), (2, 3, 12), (1, 4, 24), (1, 6, 24),
              (1, 5, 8), (5, 8, 40), (1, 5, 40), (1, 8, 40),
              (1, 6, 9), (2, 3, 18), (1, 6, 16), (3, 8, 48)):
        add(*t)
    for r in (12, 21, 24):
        add(1, 9, r)
        add(3, r//3, 3*r)
    for t in ((1, 16, 24), (2, 3, 48), (2, 2, 3), (2, 3, 3),
              (2, 3, 8), (3, 8, 12), (2, 3, 9), (2, 6, 9),
              (2, 5, 6), (5, 6, 15), (2, 5, 15), (2, 6, 15)):
        add(*t)
    for r in (4, 7, 8):
        add(3, 3, r)
        add(3, r, r)
    for t in ((1, 2, 32), (1, 4, 36), (1, 8, 24), (1, 8, 32),
              (1, 16, 48), (1, 24, 72), (1, 40, 120), (1, 48, 144),
              (3, 8, 24), (3, 16, 48), (3, 40, 120), (5, 8, 24),
              (8, 9, 24), (8, 15, 24)):
        add(*t)
    require(len(triples) == len(set(triples)) == 102, 'Table I expansion')
    return sorted(triples)


def forms(reduced=False):
    keep = sorted(t for t in table_one() if t != (1, 12, 36) and all(k % 7 for k in t))
    require(len(keep) == 95, 'form count')
    require(OMIT.issubset(keep) and len(OMIT) == 14, 'omissions')
    return [f for f in keep if f not in OMIT] if reduced else keep


def check_lists(expected, lean):
    src = (HERE / 'roots.cpp').read_text(encoding='utf-8')
    part = src.split('tri table[]={', 1)[1].split('};', 1)[0]
    cpp = re.findall(r'\{(\d+),(\d+),(\d+)\}', part)
    require(expected == [tuple(map(int, r)) for r in cpp], 'C++ form list')
    part = lean.read_text(encoding='utf-8').split('def forms : List Triple := [', 1)[1].split(']', 1)[0]
    triples = re.findall(r'⟨(\d+),(\d+),(\d+)⟩', part)
    require(expected == [tuple(map(int, r)) for r in triples], 'Lean form list')
    short = lean.parent.parent/'Gram'/'Verified.lean'
    head = short.read_text(encoding='utf-8').split('def selected : List Triple :=', 1)[1]
    triples = re.findall(r'⟨(\d+),(\d+),(\d+)⟩', head.split(']', 1)[0])
    require(forms(True) == [tuple(map(int, r)) for r in triples], 'Lean reduced list')
    part = src.split('tri omit[]={', 1)[1].split('};', 1)[0]
    cpp = re.findall(r'\{(\d+),(\d+),(\d+)\}', part)
    require(len(cpp) == len(OMIT) and OMIT == {tuple(map(int, r)) for r in cpp},
            'C++ exclusions')


@cache
def poly(a, D):
    # The base is 2^32. Each coefficient of the product is at most D^2.
    return sum(1 << (32*t) for t in {a*i*i % D for i in range(D)})


@cache
def image(g, D):
    a, b, c = g
    u = poly(a, D)*poly(b, D)*poly(c, D)
    bs = u.to_bytes(12*D, 'little')
    return frozenset(i % D for i in range(3*D) if bs[4*i:4*i+4] != bytes(4))


def profile(p, m, g, h):
    D = p**(m + (4 if p == 2 else 2))
    attained = {h*x % D for x in image(g, D)}
    # Project the excluded set recursively, taking the complement last.
    missing = set(range(D)).difference(attained)
    valid = set()
    t = p**m
    while t:
        missing = {r % t for r in missing}
        valid.update(t+r for r in range(t) if r not in missing)
        t //= p
    return valid


@cache
def choices(n):
    return [n//(b*b) for b in range(1, isqrt(n)+1)
            if n % (b*b) == 0 and n//(b*b) <= 360]


@cache
def tables(reduced=False):
    shapes = {}
    for g in forms(reduced):
        for h in (2**i*3**j for i in range(9) for j in range(6)):
            variants = {tuple(sorted(x)) for x in product(*(choices(h*a) for a in g))
                        if gcd(*x) == 1 and 16*min(x) >= max(x)}
            if not variants:
                continue
            s = profile(2, 8, g, h)
            t = profile(3, 5, g, h)
            v = sum(1 << (r-5) for r in profile(5, 1, g, h) if r >= 5)
            if not s or not t or not v:
                continue
            # One byte per residue at three. One bit per residue at five.
            word = sum(v << (8*r) for r in t)
            for f in variants:
                row = shapes.setdefault(f, [0]*512)
                for r in s:
                    row[r] |= word
    ids = {0: 0}
    codes = {f: [ids.setdefault(v, len(ids)) for v in shapes[f]] for f in sorted(shapes)}
    return [v.to_bytes(486, 'little') for v in ids], codes


def export(path, reduced=False):
    rows, codes = tables(reduced)
    with Path(path).open('x', encoding='ascii', newline='\n') as fp:
        print(len(rows), len(codes), file=fp)
        for row in rows:
            print(*row, file=fp)
        for f, c in codes.items():
            print(*f, *c, file=fp)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, default=HERE.parent/'lean/Pollock/Companion/Forms.lean')
    parser.add_argument('--export', type=Path)
    parser.add_argument('--reduced', action='store_true')
    args = parser.parse_args()
    check_lists(forms(), args.lean)
    rows, codes = tables(args.reduced)
    require((len(rows), len(codes)) == (83, 1155 if args.reduced else 1226), 'unexpected family sizes')
    if args.export:
        export(args.export, args.reduced)
    print('PASS', len(forms(args.reduced)), 'regular forms,', len(codes), 'shapes,', len(rows), 'rows')
