"""Produce a kernel-checkable seven-term certificate for a single integer."""
import argparse
from functools import cache
from itertools import product
import json
from math import gcd, isqrt
from pathlib import Path

from digits import obstruction
from profiles import choices, forms, require, table_one


def octa(x):
    return (2*x*x*x+x)//3


def root(n):
    """Largest nonnegative x with x^3 <= n."""
    x = 1 << ((n.bit_length()+2)//3)
    while x:
        t = (2*x+n//(x*x))//3
        if t >= x:
            break
        x = t
    require(x**3 <= n < (x+1)**3, 'cube root')
    return x


def inverse_two(n, k):
    x, bits = n % 2, 1
    while bits < k:
        bits = min(2*bits, k)
        m = 1 << bits
        x = (x-(2*x**3+x-3*n)*pow(6*x*x+1, -1, m)) % m
    require((octa(x)-n) % (1 << k) == 0, 'binary inverse')
    return x


def inverse_three(n):
    xs, m = [0, 1, 2], 3
    for _ in range(18):
        require(len(xs) == 3 and all((2*x**3+x-3*n) % m == 0 for x in xs), 'ternary roots')
        yield tuple(xs)
        nxt = [x+d*m for x in xs for d in range(3)]
        m *= 3
        xs = [x for x in nxt if (2*x**3+x-3*n) % m == 0]


@cache
def shapes():
    """Keep every admissible scaling before the local filters."""
    out = {}
    for g in forms():
        for i, j in product(range(9), range(6)):
            h = 2**i*3**j
            for k in product(*(choices(h*a) for a in g)):
                f = tuple(sorted(k))
                if gcd(*f) != 1 or f[2] > 16*f[0]:
                    continue
                w = tuple(isqrt(h*a//c) for a, c in zip(g, k))
                out.setdefault(f, []).append((h, g, k, w))
    return [(f, sorted(set(rows))) for f, rows in sorted(out.items(), key=lambda z: (max(z[0]), z[0]))]


def scales(n):
    # All dyadic and ternary exponents in the companion cover.
    e = (3*n).bit_length()
    e = (e-5)//3
    S = 1 << e
    require(e >= 32 and 16*S**3 <= 3*n < 128*S**3, 'normalization')
    x2 = inverse_two(n, e+2)
    for b, xs in enumerate(inverse_three(n)):
        q = 3**b
        for d in range(32):
            w = S >> d
            t = q*w
            if t > 4*S:
                continue
            z = x2 % (4*w)
            inv = pow(4*w, -1, 3*q)
            roots = tuple(z+4*w*((x-z)*inv % (3*q)) for x in xs)
            yield t, roots, 4*S//t


def verify(s):
    """Check an individual large-range certificate, including the sizes of all tuples."""
    keys = ('n', 'f', 'g', 'k', 'c', 't', 'u', 'h', 'b')
    require(isinstance(s, dict) and set(s) == set(keys), 'certificate fields')
    n, f, g, k, c, t, u, h, b = (s[i] for i in keys)
    require(all(isinstance(v, (list, tuple)) and len(v) == 3 for v in (f, g, k, c)), 'triples')
    require(all(type(x) is int for x in (n, *f, *g, *k, *c, t, u, h, b)), 'integer fields')
    require(tuple(g) in table_one() and sorted(k) == list(f), 'shape')
    require(min(*f, *c, t, u, h) > 0 and 0 <= h*b < f[0]**3*t*t, 'box')
    require(all(x*z*z == h*y for x, y, z in zip(k, g, c, strict=True)), 'substitution')
    require(n == octa(u)+2*sum(octa(x*t) for x in f)+4*t*h*b, 'identity')
    require(obstruction(tuple(g), b) is None, 'local tests')


def solve(n):
    require(n >= 2**100, 'large range')
    powers = list(scales(n))
    for f, routes in shapes():
        a, _, last = f
        for t, roots, bound in powers:
            if last > bound:
                continue
            r = n-2*sum(octa(x*t) for x in f)
            if r <= 0:
                continue
            upper = root(3*r//2)
            if octa(upper) > r:
                upper -= 1
            require(octa(upper) <= r < octa(upper+1), 'last index')
            for x in roots:
                # Shifting by -2t*sum(f) absorbs the six fixed terms.
                u = upper-(upper-x+2*t*sum(f)) % (12*t)
                while u > 0:
                    m, rem = divmod(r-octa(u), 4*t)
                    require(rem == 0, 'shifted congruence')
                    if m >= a**3*t*t:
                        break
                    for h, g, k, c in routes:
                        b, left = divmod(m, h)
                        if not left and obstruction(g, b) is None:
                            s = dict(n=n, f=f, g=g, k=k, c=c, t=t, u=u, h=h, b=b)
                            verify(s)
                            return s
                    u -= 12*t
    raise ValueError('no certificate found')


def data(n):
    require(type(n) is int and n >= 1, 'positive integer')
    if n < 2**100:
        return dict(n=n, proof='theorem3_kernel' if n < 251 else 'kernel_positive')
    return solve(n)


def literal(s):
    def tri(key):
        return '⟨'+','.join(map(str, s[key]))+'⟩'
    return ('⟨'+','.join(tri(k) for k in ('f', 'g', 'k', 'c'))+',\n    '+
            ',\n    '.join(str(s[k]) for k in ('t', 'u', 'h', 'b'))+'⟩')


def lean(s):
    n = s['n']
    require(type(n) is int and n >= 1, 'positive integer')
    if n < 2**100:
        require(s == data(n), 'small proof')
    if n < 251:
        return (f'example : ∃ f : Fin 7 → ℕ, {n} = ∑ i, oct (f i) :=\n'
                f'  theorem3_kernel {n} (by decide +kernel) (by decide +kernel)\n')
    head = f'example : Strict.Sum 7 {n} :=\n'
    if n < 2**100:
        return head+f'  kernel_positive {n} (by decide +kernel) (by decide +kernel)\n'
    verify(s)
    return head+f'  Table.seven _\n    {literal(s)}\n    (by decide +kernel)\n'


def write_lean(path, answers):
    source = ('import Pollock.Table.Individual\nopen Pollock\n\n'
              'set_option maxRecDepth 8192\n\n'+'\n'.join(map(lean, answers)))
    with path.open('x', encoding='utf-8', newline='\n') as out:
        out.write(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('numbers', type=int, nargs='+')
    parser.add_argument('--lean', type=Path, help='write a new UTF-8 Lean file')
    args = parser.parse_args()
    if min(args.numbers) < 1:
        parser.error('positive integers required')
    answers = [data(n) for n in args.numbers]
    if args.lean:
        write_lean(args.lean, answers)
    else:
        for s in answers:
            print(json.dumps(s, separators=(',', ':')))


if __name__ == '__main__':
    main()
