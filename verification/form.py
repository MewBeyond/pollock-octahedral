"""Produce an integer certificate using the single form 15,19,26.

The smooth window is guaranteed from N0+1 onwards. The fast search for
the three coordinates is bounded and may be inconclusive. All successful
results are verified by direct evaluation, without an analytic hypothesis.
"""
import argparse
import json
from math import gcd, isqrt
from witness import raw, unit_root, verify
from audit import require, octahedral as octa

N0 = 46900 * 2**189 - 1
ABC = (15, 19, 26)


def smooth(n):
    """In decreasing scale order, try the 41 families from the proof."""
    out = []
    for i in range(41):
        b = 12*i % 41
        u = 3**b
        a = 64-u.bit_length()
        t = u << a
        require(2**63 <= t < 2**64, "base scale")
        if 46900*t**3 > n:
            continue
        j = ((n//(46900*t**3)).bit_length()-1)//3
        t <<= j
        require(46900*t**3 <= n < 46900*(2*t)**3, "scaled bracket")
        if n <= 50580*t**3:
            out.append((t, a+j, b))
    if n > N0:
        require(out, "gap in smooth cover")
    return sorted(out, reverse=True)


def lifts(n, t, a, b):
    """Solve at two and three. Use each possible starting residue at three."""
    left, right = 2**(a+3), 3**(b+1)
    require(left*right == 24*t, "scale")
    center = 2*sum(octa(k*t) for k in ABC)
    require(center == 37080*t**3 + 40*t, "centers")
    w = n-center-4*t
    x = unit_root(w, left)
    for y in range(3):
        m = 3
        while m < right:
            m = min(m*m, right)
            y = (y-(raw(y)-3*w)*pow(6*y*y+1, -1, m)) % m
        require((raw(y)-3*w) % right == 0, "ternary lift")
        u = x + left*((y-x)*pow(left, -1, right) % right)
        u = u or 24*t
        m, r = divmod(n-center-octa(u), 4*t)
        require(0 < u <= 24*t and r == 0 and m % 2, "odd residual")
        require(10**40 <= 150*t*t <= m < 3375*t*t, "residual window")
        yield u, m


def root(d, l):
    """Try a modular square root. Return only a checked answer.

    The usual prime-modulus steps also run on composite candidates here.
    Every loop is bounded and no primality test is trusted.
    """
    if l < 3 or l % 2 == 0 or gcd(d, l) != 1:
        return None
    d %= l
    if l % 4 == 3:
        x = pow(d, (l+1)//4, l)
    else:
        s, q = 0, l-1
        while not q % 2:
            s, q = s+1, q//2
        if pow(d, (l-1)//2, l) != 1:
            return None
        z = next((k for k in range(2, 48) if pow(k, (l-1)//2, l) == l-1), None)
        if z is None:
            return None
        c, x, w = pow(z, q, l), pow(d, (q+1)//2, l), pow(d, q, l)
        while w != 1:
            i, a = 0, w
            while i < s and a != 1:
                i, a = i+1, a*a % l
            if i >= s:
                return None
            h = pow(c, 1 << (s-i-1), l)
            c, x, s = h*h % l, x*h % l, i
            w = w*c % l
    return x if (x*x-d) % l == 0 else None


def binary(r):
    """Find a point of 19 y^2 + 26 z^2 = r by short Euclidean descents."""
    if r < 0:
        return None
    for k in (19, 26):
        a = isqrt(r//k)
        if k*a*a == r:
            return (a, 0) if k == 19 else (0, a)
    if gcd(r, 2*19*26) != 1:
        return None
    # Small factors 3 and 5 can be forced when they divide m.
    d = gcd(15, r)
    l = r//d
    if l <= 1 or gcd(l, d) != 1:
        return None
    if any(l > p and l % p == 0 for p in (3, 5, 7, 11, 17, 23, 29, 31, 37, 41, 43, 47)):
        return None
    if pow(2, l-1, l) != 1:
        return None
    t = root(-19*26, l)
    if t is None:
        return None
    for k in range(d):
        v = t+l*k
        if (v*v+19*26) % r:
            continue
        b, a, y, z = r, v, 0, 1
        # Consecutive convergents to v/r give possible (19*y, z).
        # Only the equation itself certifies the result.
        while a and 26*z*z <= r:
            if a % 19 == 0 and a*a+19*26*z*z == 19*r:
                return a//19, z
            f, g = divmod(b, a)
            b, a, y, z = a, g, z, y+f*z
    return None


def coordinates(m, limit=8192):
    """Check each axis before searching downwards from the largest even x."""
    if limit <= 0:
        return None
    for i, a in enumerate(ABC):
        r = isqrt(m//a)
        if a*r*r == m:
            return tuple(r if j == i else 0 for j in range(3))
    x0 = isqrt(m//15)
    x0 -= x0 % 2
    for i in range(min(limit, x0//2+1)):
        x = x0-2*i
        pair = binary(m-15*x*x)
        if pair is not None:
            return x, *pair
    return None


def check(data):
    """Independently check the link from the displayed form to seven terms."""
    keys = {"n", "a", "b", "T", "u", "m", "xyz", "indices", "terms"}
    require(isinstance(data, dict) and set(data) == keys, "certificate fields")
    for name, length in (("xyz", 3), ("indices", 7), ("terms", 7)):
        require(isinstance(data[name], list) and len(data[name]) == length, name)
        require(all(type(x) is int for x in data[name]), "integer entries")
    n, a, b = data["n"], data["a"], data["b"]
    t, u, m = data["T"], data["u"], data["m"]
    v = data["xyz"]
    require(all(type(x) is int for x in (n, a, b, t, u, m)), "integer parameters")
    require(n > N0 and 0 <= a < t.bit_length() and 0 <= b <= 40 and t == 2**a*3**b, "scale")
    require(t >= 2**63 and 46900*t**3 <= n <= 50580*t**3, "interval")
    require(0 < u <= 24*t and 10**40 <= m < 3375*t*t and m % 2 == 1, "inputs")
    require(len(v) == 3 and min(v) >= 0, "coordinates")
    require(m == sum(k*x*x for k, x in zip(ABC, v)), "ternary form")
    require(n == 37080*t**3 + 40*t + 4*t*m + u*(2*u*u+1)//3, "reduction")
    indices = [u] + [k*t+sign*x for k, x in zip(ABC, v) for sign in (-1, 1)]
    require(indices == data["indices"] and min(indices) > 0, "pair indices")
    require(verify(n, 7, indices) == data["terms"], "seven terms")
    return True


def solve(n, limit=8192):
    require(n > N0 and limit >= 0, "need n > N0 and nonnegative search limit")
    for t, a, b in smooth(n):
        for u, m in lifts(n, t, a, b):
            v = coordinates(m, limit)
            if v is None:
                continue
            indices = [u] + [k*t+sign*x for k, x in zip(ABC, v) for sign in (-1, 1)]
            data = dict(n=n, a=a, b=b, T=t, u=u, m=m, xyz=list(v),
                        indices=indices, terms=[octa(i) for i in indices])
            check(data)
            return data
    return None


def lean(data):
    """A direct application with every numerical premise checked by reduction."""
    check(data)
    nums = [data[k] for k in ("n", "a", "b", "u", "m")] + data["xyz"]
    return ("example : PositiveSeven "+str(nums[0])+" :=\n"
            "  Certificate.seven (show Certificate.Check\n    "+
            "\n    ".join(map(str, nums))+" by decide +kernel)\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="*")
    parser.add_argument("--limit", type=int, default=8192)
    parser.add_argument("--lean", action="store_true", help="write Lean source to standard output")
    args = parser.parse_args()
    numbers = args.n or [N0+1]
    if args.limit < 0 or any(n <= N0 for n in numbers):
        parser.error(f"need n > {N0} and a nonnegative limit")
    if args.lean:
        data = [solve(n, args.limit) for n in numbers]
        if not all(data):
            parser.error("bounded search inconclusive, no Lean file emitted")
        print("import Pollock.Certificates\nopen Pollock\n")
        for result in data:
            print(lean(result))
    else:
        for number in numbers:
            print(json.dumps(solve(number, args.limit) or
                             {"n": number, "status": "inconclusive"}, separators=(",", ":")))
