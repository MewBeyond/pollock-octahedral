"""Recover and verify explicit octahedral indices for positive integers.

By default use seven slots through the certified B7 and eight above it.
Use --eight to exercise the unconditional eight-term construction directly.
Above B7, --try-seven attempts a bounded search before using eight slots.
Every emitted decomposition is checked with exact integer arithmetic.
"""
import argparse
from bisect import bisect_right
from functools import cache, lru_cache
from math import isqrt
from pathlib import Path
import json
import re

from audit import START, greedy, octahedral as octa, require


def index(n):
    """Largest j >= 0 with O_j <= n, without a floating-point cube root."""
    require(n >= 0, "negative remainder")
    a, b = 0, 1 << ((n.bit_length()+4)//3)
    while a+1 < b:
        j = (a+b)//2
        if octa(j) <= n:
            a = j
        else:
            b = j
    require(octa(a) <= n < octa(a+1), "index bracket")
    return a


def peel(n, lower, upper, j):
    i = min(index(n-lower), j)
    r = n-octa(i)
    require(1 <= i <= j and lower <= r <= upper, "interval extension")
    return i, r


@cache
def layers(j, k, bound, first):
    values = tuple(octa(i) for i in range(first, j+1))
    bits = [1]
    mask = (1 << (bound+1))-1
    for _ in range(k):
        new = 0
        for a in values:
            new |= bits[-1] << a
        bits.append(new & mask)
    return bits


def small(n, j, k, bound, first=1):
    require(0 <= n <= bound, "table range")
    v = layers(j, k, bound, first)
    if not ((v[-1] >> n) & 1):
        return None
    result = []
    for i in reversed(range(k)):
        for a in range(first, j+1):
            if octa(a) <= n and (v[i] >> (n-octa(a))) & 1:
                result.append(a)
                n -= octa(a)
                break
        else:
            raise ArithmeticError("inconsistent bit table")
    require(n == 0, "backtracking")
    return result


def raw(x):
    return 2*x**3+x


@cache
def moves():
    m = {(i+205*j) % 324: (i, j) for i in range(21) for j in range(21)
         if (i+1)**3 + (j+1)**3 <= 9331}
    require(len(m) == 324, "move table")
    return m


def two_free(n):
    """Find the composite scale and both positive free indices."""
    base = 27**2
    while 41*(93*base)**3 <= 50*n:
        base *= 3
    p = max(c*base for c in range(31, 94, 2) if 41*(c*base)**3 <= 50*n)
    D = p//27
    require(n <= p**3 and D % 27 == 0, "composite scale")
    rem = n-p*(p*p+5)//2
    x = (3, 6, 0, 6, 15, 9, 15, 0, 18)[rem % 9]
    y = (4, 4, 13, 23, 4, 13, 23, 14, 13)[rem % 9]
    m = 27
    while D % (3*m) == 0:
        x += m*(((3*rem - raw(x) - raw(y))//m) % 3)
        m *= 3
    d = D//m
    require(1 <= d <= 93 and d % 3 and d % 2, "coprime part")
    t = {raw(x+m*i) % d: x+m*i for i in range(d)}
    for i in range(d):
        b = y+m*i
        h = (3*rem-raw(b)) % d
        if h in t:
            x, y = t[h] or D, b or D
            break
    else:
        raise ArithmeticError("initial residues")
    e, r = divmod(3*rem-raw(x)-raw(y), D)
    require(r == 0 and (y*y-205*x*x-34) % 27 == 0, "initial congruences")
    i, j = moves()[e*pow(163+168*x*x, -1, 324) % 324]
    u, v = x+D*i, y+D*j
    k, s = divmod(rem-octa(u)-octa(v), 4*p)
    require(0 < u and 0 < v and s == 0 and 0 <= 8*k < p*p-1, "pair window")
    return p, u, v, k


def square_pair(m):
    """Try short Euclidean descents. Success is certified by the sum."""
    a = isqrt(m)
    if a*a == m:
        return a, 0
    for b in (2, 3, 5, 7, 11, 13, 17):
        r = pow(b, (m-1)//4, m)
        if (r*r+1) % m:
            continue
        a, r = m, min(r, m-r)
        while r*r > m:
            a, r = r, a % r
        z = isqrt(m-r*r)
        if z*z + r*r == m:
            return r, z
    return None


def triangular_triple(k):
    target = 8*k+3
    first = isqrt(target)
    first -= 1-first % 2
    for x in range(first, 0, -2):
        pair = square_pair((target-x*x)//2)
        if pair is not None:
            a, b = pair
            y, z = a+b, abs(a-b)
            require(x*x+y*y+z*z == target and y % 2 and z % 2, "three squares")
            return (x-1)//2, (y-1)//2, (z-1)//2
    # Exhaustive fallback. No prime-distribution assumption is needed.
    for x in range(first, 0, -2):
        y, z = 1, isqrt(target-x*x)
        z -= 1-z % 2
        while y <= z:
            delta = x*x+y*y+z*z-target
            if delta == 0:
                return (x-1)//2, (y-1)//2, (z-1)//2
            if delta > 0:
                z -= 2
            else:
                y += 2
    raise ArithmeticError("three squares")


def eight(n):
    if n <= 220:
        return small(n, 6, 8, 220) or small(n, 6, 8, 220, 0)
    if n <= 14176:
        return small(n, 27, 8, 14176)
    if n < 10**13:
        result = []
        for a, b, j in ((14176, 3469810587, 41652), (14175, 6013231, 1732),
                        (14174, 100000, 207)):
            i, n = peel(n, a, b, j)
            result.append(i)
        return result + small(n, 53, 5, 100000)
    p, u, v, k = two_free(n)
    result = [u, v]
    r = (p-1)//2
    for x in triangular_triple(k):
        result.extend((r+1+x, r-x))
    return result


@lru_cache(maxsize=1)
def pair_pool(m):
    o = [octa(i) for i in range(1, m+1)]
    return {x+y for i, x in enumerate(o) for y in o[:i+1]}


def restore(a, o, m):
    i, j = 1, m
    while i <= j:
        if o[i]+o[j] == a:
            return [i, j]
        if o[i]+o[j] < a:
            i += 1
        else:
            j -= 1
    return None


def four(n):
    """Two unrestricted large indices and a fast small-pair lookup."""
    last = index(n-3)
    o = [octa(i) for i in range(last+1)]
    for size in (480, 1152):
        pool = pair_pool(size)
        top = 2*octa(size)
        for i in range(last, 0, -1):
            rem = n-o[i]
            if rem > o[i]+top:
                break
            j = bisect_right(o, rem-2, 1, i+1)-1
            while j >= 1 and rem-o[j] <= top:
                if rem-o[j] in pool:
                    pair = restore(rem-o[j], o, min(last, size))
                    require(pair, "pair lookup")
                    return [i, j] + pair
                j -= 1
        if last <= size:
            break
    # Complete ordered search, independent of the restricted triple sieve.
    for i in range(last, 0, -1):
        rem = n-o[i]
        if rem > 3*o[i]:
            break
        j = bisect_right(o, rem-2, 1, i+1)-1
        while j >= 1 and rem <= 3*o[j]:
            pair = restore(rem-o[j], o, j)
            if pair is not None:
                return [i, j] + pair
            j -= 1
    raise ArithmeticError("four positive terms")


def bound():
    source = Path(__file__).resolve().parents[1]/"lean"/"Pollock"/"Range.lean"
    b4 = int(re.search(r"^def B₄ : ℕ := ([0-9]+)$", source.read_text(encoding="utf-8"), re.M)[1])
    return b4, list(greedy(b4, 3, True))[-1][-1]


def seven(n, b4):
    if n <= 250:
        return small(n, 7, 7, 250) or small(n, 7, 7, 250, 0)
    if n <= 1509:
        return small(n, 13, 7, 1509)
    if n <= START+2:
        i, n = peel(n, 1509, 500000, 499)
        return [i] + small(n, 90, 6, 500000)
    steps = list(greedy(b4, 3, True))
    result = []
    for k, j, _ in reversed(steps):
        i, n = peel(n, START+k-5, b4 if k == 5 else steps[k-6][2], j)
        result.append(i)
    return result + four(n)


def unit_root(n, power):
    """Lift 2x^3+x = 3n modulo a binary power by exact Newton steps."""
    x = n % 2
    m = 2
    while m < power:
        m = min(m*m, power)
        x = (x-(raw(x)-3*n)*pow(6*x*x+1, -1, m)) % m
    require((raw(x)-3*n) % power == 0, "binary lift")
    return x


def three_trial(m, limit=2048):
    """Bounded search for three squares. Returning None is inconclusive."""
    if m == 0:
        return (0, 0, 0)
    scale = 1
    while m % 4 == 0:
        scale *= 2
        m //= 4
    if m % 8 == 7:
        return None
    largest = isqrt(m)
    parity = int(m % 4 != 1)
    first = largest - (largest-parity) % 2
    den = 2 if m % 4 == 3 else 1
    for a in range(first, max(-1, first-2*limit), -2):
        rem = (m-a*a)//den
        if rem > 97 and any(rem % p == 0 for p in (3, 7, 11, 19, 23, 31, 43, 47)):
            continue
        pair = square_pair(rem)
        if pair is None:
            continue
        b, c = pair
        if den == 2:
            b, c = b+c, abs(b-c)
        require(a*a+b*b+c*c == m, "symmetric norm")
        return (a*scale, b*scale, c*scale)
    return None


def experiment(n, cap=255):
    """Look for a symmetric seven-term solution with a small odd part.

    No bound on the least successful odd part is assumed or claimed.
    """
    top = 1 << ((n.bit_length()+2)//3)
    while 4*top**3 > n:
        top //= 2
    if not top:
        return None
    lift = unit_root(n, 4*top)
    for b in range(1, cap+1, 2):
        step = top
        while 4*(b*step)**3 > n:
            step //= 2
        if step == 0:
            break
        t = b*step
        base = (lift+2*t) % (4*step)
        total = n-6*octa(t)
        if total < 1:
            continue
        for u in range(base or (4*step), 4*t, 4*step):
            if (raw(u % (3*b))-3*n) % (3*b):
                continue
            m, r = divmod(total-octa(u), 4*t)
            require(r == 0, "CRT")
            if m < 0:
                break
            if m >= t*t:
                continue
            triple = three_trial(m)
            if triple is not None:
                result = [u]
                for x in triple:
                    result.extend([t-x, t+x])
                return result
    return None


def verify(n, k, indices):
    require(type(n) is int and n >= 1 and type(k) is int and k in (7, 8), "input")
    require(isinstance(indices, (list, tuple)) and len(indices) == k, "slots")
    require(all(type(j) is int and j >= 0 for j in indices), "nonnegative integer indices")
    require(n < (221 if k == 8 else 251) or min(indices) > 0, "positivity")
    # Re-evaluate from the pyramidal formula with a separate convention.
    def pyramid(j):
        return j*(j+1)*(2*j+1)//6
    terms = [pyramid(i)+pyramid(i-1) for i in indices]
    require(sum(terms) == n, "incorrect sum")
    return terms


def solve(n, force_eight=False, try_seven=False):
    require(n >= 1, "a positive integer is required")
    b4, b7 = bound()
    k = 8 if force_eight or n > b7 else 7
    trial = experiment(n) if try_seven and not force_eight and n > b7 else None
    if trial is not None:
        k = 7
        indices = sorted(trial)
    else:
        indices = sorted(eight(n) if k == 8 else seven(n, b4))
    terms = verify(n, k, indices)
    return dict(n=n, slots=k, indices=indices, terms=terms)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--eight", action="store_true")
    options.add_argument("--try-seven", action="store_true",
                         help="try seven beyond B7 and fall back to eight")
    args = parser.parse_args()
    for number in args.n:
        print(json.dumps(solve(number, args.eight, args.try_seven), separators=(",", ":")))
