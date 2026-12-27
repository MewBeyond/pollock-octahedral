"""Replay the arithmetic in the regularity and quaternion certificates.

The Lean checks stand on their own. This script recomputes the finite
counts used in the companion note from the literal witnesses.
"""
from ast import literal_eval
from collections import Counter
from itertools import product
from math import gcd

from profiles import HERE, OMIT, check_lists, forms, require, table_one

LEAN = HERE.parent/'lean'/'Pollock'
GRAM = LEAN/'Gram'
SWITCH = LEAN/'Switch'
ID = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def read_tuple(s):
    return literal_eval(s.replace('⟨', '(').replace('⟩', ')'))


def qform(g, v):
    a, b, c, r, s, t = g
    x, y, z = v
    return a*x*x + b*y*y + c*z*z + 2*(r*y*z + s*x*z + t*x*y)


def mv(m, v):
    return tuple(sum(x*y for x, y in zip(row, v)) for row in zip(*m))


def isometry(g, h, m, left, right):
    """The origin, the three vectors and all three pairwise sums suffice."""
    for v in product(range(2), repeat=3):
        require(left*qform(g, mv(m, v)) == right*qform(h, v), ('matrix', m, v))


def fixed(g, s, d, r):
    if r < 1 or d % r:
        return False
    # Terms of degree 2 in a displacement of step d vanish modulo dr.
    for e in ID:
        t = tuple(x+d*y for x, y in zip(s, e))
        if (qform(g, t)-qform(g, s)) % (d*r):
            return False
    return True


def verify(g, h, data, special):
    k, d, fwd, back, modulus, sq, vals, factors = data
    require(k > 0 and d > 0 and modulus > 0 and any(m % modulus == 0 for m in (128, 9, 5)),
            ('scales', k, d, modulus))
    require(g[3:] == (0, 0, 0), ('diagonal', g))
    isometry(h, g, fwd, 1, k)
    for m in back:
        isometry(g, h, m, k, d*d)
    squares = {i*i % modulus for i in range(modulus)}
    require(squares == set(sq), ('square residues', modulus))
    a, b, c = g[:3]
    img = {k*(a*x+b*y+c*z) % modulus for x, y, z in product(squares, repeat=3)}
    require(img == set(vals), ('attained residues', g))
    counts = Counter()
    for s in product(range(d), repeat=3):
        v = qform(h, s)
        if special and (8*k) % d == 0 and fixed(h, s, d, 8*k//d) and v % (8*k) == k:
            counts['switch'] += 1
        elif any(all(x % d == 0 for x in mv(m, s)) for m in back):
            counts['hit'] += 1
        else:
            require(any(modulus % (d*r) == 0 and fixed(h, s, d, r)
                        and all((v-t) % (d*r) for t in vals) for r in factors),
                    ('unresolved', g, h, s))
            counts['block'] += 1
    return counts


def check_bases():
    # A reduced matrix has xyz <= 4 det(A). Test the necessary exterior
    # square condition independently, with no data from the Lean catalogue.
    base = {
        1: (1, 1, 1, 0, 0, 0), 3: (1, 1, 3, 0, 0, 0),
        5: (1, 2, 3, 1, 0, 0), 15: (2, 2, 5, 0, 0, 1),
        21: (1, 1, 21, 0, 0, 0)
    }
    places = {1: (2,), 3: (3,), 5: (5,), 15: (2, 3, 5), 21: (2, 3, 7)}
    sq = {p: {v*v % p for v in range(p)} for p in (3, 5, 7)}
    winners = set()
    total = 0
    for x in range(1, 5):
        for y in range(x, 10):
            for z in range(y, 84//(x*y)+1):
                for u, v, w in product(range(-(y//2), y//2+1),
                                       range(-(x//2), x//2+1), range(-(x//2), x//2+1)):
                    if u*v*w < 0 and 2*(abs(u)+abs(v)+abs(w)) > x+y:
                        continue
                    d = x*y*z+2*u*v*w-x*u*u-y*v*v-z*w*w
                    if d not in base:
                        continue
                    total += 1
                    adj = (y*z-u*u, x*z-v*v, x*y-w*w, v*w-x*u, w*u-y*v, u*v-z*w)
                    if all(any(-qform(adj, a) % p not in sq[p] for a in product(range(p), repeat=3))
                           for p in sq if d % p == 0):
                        winners.add((x, y, z, u, v, w))
    want = set(base.values()) | {(x, y, z, -u, v, -w) for x, y, z, u, v, w in base.values()}
    require(winners == want, ('marked matrices', winners))
    checked = 0
    for d, g in base.items():
        for p in places[d]:
            # Use the long test here, enumerating all vectors mod 8 or p^2.
            for s in product(range(8 if p == 2 else p*p), repeat=3):
                checked += 1
                n = qform(g, s)
                if n % (p*p) == 0:
                    require(all(t % p == 0 for t in s), ('division', g, p, s))
                if p == 2:
                    require(d*n % 8 != 7, ('binary', g, s))
                elif n % p == 0 and n % (p*p):
                    require(-(d//p)*(n//p) % p not in sq[p], ('odd', g, p, s))
    print('PASS marked matrices', len(winners), 'of', total, 'and', checked, 'local vectors')


def full_list():
    src = (LEAN/'Table'/'Entries.lean').read_text(encoding='utf-8')
    head = src.split('def six : List Triple := ', 1)[1].split('\n\n', 1)[0]
    six = read_tuple(head)
    extended = forms() + [(1, 12, 36)] + six
    require(len(extended) == 102 and sorted(extended) == table_one(), 'full list')
    require(all(any(a % 7 == 0 for a in g) for g in six), 'six forms')
    for g, k in zip(six, (1, 21, 1, 7, 3, 7), strict=True):
        a, b, c = sorted(k*v for v in g)
        weights = [a, b, c]
        weights.remove(21)
        require(weights == [k*k, (9 if g in ((1, 9, 21), (3, 7, 63)) else 1)*k*k],
                ('scaling', g))
    for scale, pairs in [(120, [(8, 61), (3, 41), (5, 97)]),
                         (840, [(8, 61), (3, 41), (5, 97), (21, 241)])]:
        for b, n in pairs:
            require((1, b, b) in extended and n % b not in {x*x % b for x in range(b)},
                    ('obstruction', b, n))
        for c in range(1, scale):
            require(any((pow(n, -1, 840 if b == 21 else 120)-1) %
                        gcd(c, 840 if b == 21 else 120) == 0 for b, n in pairs),
                    ('multiplier', c))
    print('PASS 102 entries, six scalings, sharp multipliers 120 and 840')


def transfers():
    check_lists(forms(), LEAN/'Companion'/'Forms.lean')
    extra = (SWITCH/'Verified.lean').read_text(encoding='utf-8').split('def extra :', 1)[1]
    fs = read_tuple(extra[extra.index('['):extra.index(']')+1])
    require(len(fs) == 14 and set(fs) == OMIT, 'fourteen additional forms')
    files = sorted(GRAM.glob('Routes*.lean'))
    files += [SWITCH/f'Check{i}.lean' for i in (1, 2, 3, 4, 7, 8, 9, 5, 6)]
    seen = {}
    total = Counter()
    for path in files:
        for block in path.read_text(encoding='utf-8').split('\ntheorem ')[1:]:
            name = block.split()[0]
            require(name not in seen, 'repeated label')
            g = read_tuple(block.split(' : Regular ')[-1].split(' :=')[0])
            if 'apply transfer' in block:
                kind, data = block.split('apply transfer')[1].split('\n', 1)
                special = kind.startswith('_split')
                dep = kind.removeprefix('_split').split()[0]
                if dep == 'r':
                    dep = {'reg_1_4_16': 'reg_1_1_16', 'reg_1_8_32': 'reg_1_2_32'}[name]
                route = read_tuple(data.split('⟩\n  ')[0].strip()+'⟩')
                counts = verify(g, seen[dep], route, special)
                require(bool(counts['switch']) == special, ('special branch', name))
                total.update(counts)
                total.update(transfers=1, matrices=len(route[3]), residues=route[1]**3)
            else:
                require(name in ('reg_1_1_1', 'reg_1_1_3', 'reg_det5', 'reg_det15'), name)
            seen[name] = g
    simple = {(1, 5, 25), (1, 16, 16), (1, 3, 36), (1, 4, 36), (1, 48, 144)}
    used = {g[:3] for g in seen.values() if g[3:] == (0, 0, 0)}
    require(used == set(forms())-simple, 'transfer coverage')
    require([total[x] for x in ('transfers', 'matrices', 'residues')] == [88, 379, 38982],
            total)
    print('PASS matrix certificates', dict(total))


def norm(L, q):
    a, b, c, d = q
    return a*a+b*b+L*(c*c+d*d)


def times(L, q, w):
    """Multiply (u+v*j)(r+s*j) using Gaussian integer pairs."""
    a, b, c, d = q
    e, f, g, h = w
    return (a*e-b*f-L*(c*g+d*h), a*f+b*e-L*(d*g-c*h),
            a*g-b*h+c*e+d*f, a*h+b*g+d*e-c*f)


def remove():
    total = checked = choices = 0
    for L in (1, 2, 3):
        src = (SWITCH/f'Drop{L}.lean').read_text(encoding='utf-8')
        for m in range(2, 2*L+2):
            tail = src.split(f': Drop {L} {m} :=', 1)[1]
            ws = read_tuple(tail[tail.index('['):tail.index(']')+1])
            require(all(norm(L, w) == m for w in ws), ('wrong norm', L, m))
            choices += len(ws)
            count = 0
            for v in product(range(m), repeat=4):
                total += 1
                if (norm(L, v)-m) % (m if m % 2 else 2*m):
                    continue
                require(any(all(x % m == 0 for x in times(L, v, w)) for w in ws),
                        ('missing multiplier', L, m, v))
                count += 1
            checked += count
            print('L', L, 'm', m, 'candidates', count, 'multipliers', len(ws))
    print('PASS quaternions', total, 'tuples,', checked, 'eligible,', choices, 'multipliers')


def orientation():
    for L in (1, 2, 3):
        m = 3 if L == 3 else 4
        for q in product(range(m), repeat=4):
            n = norm(L, q)
            a, b, c, d = q
            qc = (a, -b, -c, -d)
            if L == 3:
                if n % 3 == 2:
                    for x, y, z in ID:
                        v = times(L, qc, times(L, (0, L*z, 3*x, 2*y), q))
                        require(v[3] % 6 == 0, ('third', q))
            elif n % 8 == 7:
                for x, y, z in ID:
                    v = times(L, qc, times(L, (0, L*2*z, x, 2*L*y), q))
                    require((v[3]-n*2*L*y-2*L*x) % (4*L) == 0, ('second', q))
                    if L == 1:
                        require((v[1]-n*2*z-2*x) % 4 == 0, ('last', q))
                    else:
                        require(v[1] % 4 == 0, ('parity', q))
    print('PASS coordinate congruences')


if __name__ == '__main__':
    check_bases()
    full_list()
    transfers()
    remove()
    orientation()
