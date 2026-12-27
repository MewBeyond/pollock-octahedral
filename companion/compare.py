"""Cross-check C++ local tables and exercise the production digit tests."""

import argparse
from itertools import product
from pathlib import Path
import random
import subprocess
import tempfile

from profiles import HERE, check_lists, forms, require, tables

R = 2**32
ALL = (1 << 50)-1


def octa(i):
    return (2*i**3+i)//3


def mask5(v, q, u, c, j):
    """Work with S,X,e before dividing by the unit square."""
    single = [0]*5
    for i, (S, H, L) in enumerate(product((1, 2), range(5), range(5))):
        X = S*H
        e = -L*S*S*pow(8, -1, 5) % 5
        W = S*pow(v, -1, 5) % 5
        t = q*W
        Y = X-j*W
        n = octa(X)-8*S*e
        center = 2*(2*c*t**3+u*t)*pow(3, -1, 5)
        m = (n-octa(Y)-center)*pow(4*t*S*S, -1, 5) % 5
        single[m] |= 1 << i
    return [sum(v for i, v in enumerate(single) if r >> i & 1) for r in range(32)]


def read_tables(stream, reduced):
    rows, codes = tables(reduced)
    nr, nc = map(int, next(stream).split())
    require((len(rows), len(codes)) == (nr, nc), 'size mismatch')
    direct = [bytes(map(int, next(stream).split())) for _ in range(nr)]
    require(set(rows) == set(direct), 'different local rows')
    for f, ids in codes.items():
        a, b, c, *r = map(int, next(stream).split())
        require((a, b, c) == f and len(r) == 512, f)
        for i, t in enumerate(r):
            require(0 <= t < nr and direct[t] == rows[ids[i]], (f, i))
    tot = len(codes)*(2**9-1)*((3**6-1)//2)*5
    print('PASS', len(codes), 'shapes,', len(rows), 'rows,', tot, 'local Boolean entries')
    by5 = {}
    for key in product(range(1, 5), range(1, 5), range(5), range(5), range(5)):
        m = mask5(*key)
        require(m == list(map(int, next(stream).split())), ('pullback at 5', key))
        by5[key] = m
    print('PASS', len(by5)*32, 'five-adic masks with 50 states each')
    return by5


def cases(reduced):
    rng = random.Random(7531)
    rows, codes = tables(reduced)
    for i, (f, ids) in enumerate(codes.items()):
        U, C = sum(f), sum(x**3 for x in f)
        for b in range(18):
            d = (i+7*b) % 32
            v, q = 2**d, 3**b
            cap = 6 if (i+b) % 2 == 0 else 8
            X = rng.randrange(1 << 50)
            # 2 and 3 never divide s. Only the latter matters here.
            s = 6*rng.randrange(1, 10000)+1
            S = R*s
            W, T = S//v, q*S//v
            A = (6*X*X+1) % (2 << cap)
            rho = rng.randrange(3**(b+6))
            # Fix e via the root equation. The numerator is a multiple of 3.
            y = rho*(1+6*X*X)-6*X*S*rho**2+2*S*S*rho**3
            require(y % 3 == 0, 'root solvability')
            e = (y//3)*pow(8, -1, 3**(b+5)) % 3**(b+5)
            j = v*rho+2*U*q
            j += 3*q*((2*U-j)*pow(3*q, -1, 4) % 4)
            j = j % (12*q)+12*q*rng.randrange(4)
            numerator = octa(X)-8*S*e-octa(X-j*W)-2*sum(octa(t*T) for t in f)
            m, rest = divmod(numerator, 4*T)
            require(rest == 0, ('integrality', i, b))
            size = 1 << min(d+1, 33-d, cap)
            row = rows[ids[size+m % size]]
            key = (v % 5, q % 5, U % 5, C % 5, j % 5)
            for mu in range(6):
                t = 3**mu
                x = rho % (3*q*t)
                H = X*pow(S, -1, t) % t
                sigma = pow(S, -2, t)
                idx = t+m*sigma % t
                yield (i, d, b, cap, A, j, x, H, sigma, mu), key, row[idx]


def run(compiler, work, lean, reduced):
    check_lists(forms(), lean)
    src = (HERE/'roots.cpp').read_text(encoding='utf-8')
    top, marker, _ = src.rpartition('int main(')
    require(marker, 'missing entry point')
    src = top + (HERE/'probe.in').read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory(dir=work) as name:
        base = Path(name).resolve()
        cpp = base/'probe.cpp'
        exe = base/'probe.exe'
        cpp.write_text(src, encoding='utf-8')
        subprocess.run([*compiler, '-std=c++20', '-O3', '-ftrapv', '-Wall', '-Wextra',
                        '-Werror', str(cpp), '-o', str(exe)], cwd=base, check=True)
        with (base/'in').open('w', encoding='ascii') as data:
            for row, _, _ in cases(reduced):
                print(*row, file=data)
        with (base/'in').open('rb') as data, (base/'out').open('wb') as out:
            subprocess.run([str(exe)] + (['--reduced'] if reduced else []), stdin=data, stdout=out, cwd=base, check=True)
        with (base/'out').open('r', encoding='ascii') as out:
            by5 = read_tables(out, reduced)
            samples = 0
            kinds = set()
            for sample, key, z in cases(reduced):
                expected = by5[key][z]
                actual = int(next(out))
                require(actual == expected, ('mask', sample, expected, actual))
                kinds.add('all' if expected == ALL else 'some' if expected else 'none')
                samples += 1
            require(not out.read().strip(), 'unexpected trailing data')
            require(len(kinds) == 3, 'trivial sample')
            print('PASS', samples, 'single-candidate comparisons with integer octahedral sums')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work', type=Path)
    p.add_argument('--reduced', action='store_true')
    p.add_argument('--lean', type=Path, default=HERE.parent/'lean/Pollock/Companion/Forms.lean')
    p.add_argument('--cxx', nargs='+', default=['c++'])
    args = p.parse_args()
    run(args.cxx, args.work, args.lean, args.reduced)
