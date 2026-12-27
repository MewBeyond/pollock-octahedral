"""Bounded local tests for all 102 positive diagonal forms in Table I."""
from functools import cache
from itertools import product
from math import isqrt

from profiles import forms, profile, require, table_one

PLACES = (2, 3, 5, 7)


def eps(p):
    return 3 if p == 2 else 1


def valuation(n, p):
    # Used only for positive coefficients and nonzero targets.
    require(n > 0 and p in PLACES, (n, p))
    if p == 2:
        return (n & -n).bit_length()-1
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


@cache
def sums(p, reduced):
    """Possible sums after dividing out the smallest term power."""
    width = 3 if p == 2 else 1+p//2
    q = p**eps(p)
    thin = [{a*i*i % q for i in range(width)} for a in reduced]
    return frozenset((x+y+z) % q for x, y, z in product(*thin)
                     if x % p or y % p or z % p)


@cache
def candidates(p, f, r):
    q = p**eps(p)
    small = []
    for a in f:
        offset = (max(0, r-valuation(a, p))+1)//2
        b, remainder = divmod(a*p**(2*offset), p**r)
        require(remainder == 0, 'division by the minimum term power')
        small.append(b % q)
    return sums(p, tuple(sorted(small)))


def local(p, f, n):
    if n == 0:
        return True
    v, e = valuation(n, p), eps(p)
    return any((n//p**r) % p**e in candidates(p, f, r)
               for r in range(v, max(-1, v-e-2), -1))


def obstruction(f, n):
    return next((p for p in PLACES if not local(p, f, n)), None)


def check_integers(limit):
    # Form all sums with Boolean shifts, independently of the local tests.
    count = 0
    for f in table_one():
        hits = 1
        for a in f:
            old, hits = hits, 0
            for i in range(isqrt(limit//a)+1):
                hits |= old << (a*i*i)
        for n in range(limit+1):
            require(bool((hits >> n) & 1) == (obstruction(f, n) is None), (f, n))
            count += 1
    return count


def lifts(p, m, f):
    """Test all nonzero lifts as in Table.profile_iff. Zero always passes."""
    e = eps(p)
    q = p**e
    D = p**(m+1+e)
    attained = bytearray(D)
    attained[0] = 1
    # For a fixed valuation v the test depends only on the next e digits.
    for v in range(m+1+e):
        scale = p**v
        for unit in range(1, min(q, D//scale)):
            if unit % p == 0:
                continue
            n = scale*unit
            if local(p, f, n):
                for r in range(n, D, scale*q):
                    attained[r] = 1
    # Count successful lifts for each class, collapsing one digit at a time.
    t = p**m
    counts = [sum(attained[r::t]) for r in range(t)]
    valid = set()
    while t:
        valid.update(t+r for r, c in enumerate(counts) if c == D//t)
        t //= p
        counts = [sum(counts[r::t]) for r in range(t)]
    return valid


def check_profiles():
    count = 0
    for g in forms():
        for i, j in product(range(9), range(6)):
            h = 2**i*3**j
            for p, m in ((2, 8), (3, 5), (5, 1)):
                truth = profile(p, m, g, h)
                computed = lifts(p, m, tuple(h*a for a in g))
                require(computed == truth, (g, h, p, computed ^ truth))
                count += 1
    return count


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('values', nargs='*', type=int, help='a b c followed by one or more targets')
    vals = parser.parse_args().values
    if vals:
        f = tuple(sorted(vals[:3]))
        if len(vals) < 4 or f not in table_one() or min(vals[3:]) < 0:
            parser.error('use a triple from Table I and at least one nonnegative target')
        for n in vals[3:]:
            p = obstruction(f, n)
            print(f, n, 'represented' if p is None else 'obstruction at '+str(p))
        return
    require(obstruction((1, 21, 21), 241) == 7, '840 multiplier example')
    require(obstruction((1, 1, 1), 8*10**100+3) is None, 'large target')
    require(obstruction((1, 1, 1), 4**20*7) == 2, 'high valuation')
    count = check_integers(4096)
    require(count == 102*4097, 'integer tests')
    print('PASS', count, 'integer cases for 102 triples')
    count = check_profiles()
    require(count == 15390, 'profile count')
    print('PASS', count, 'complete local profiles for 95 triples')


if __name__ == '__main__':
    main()
