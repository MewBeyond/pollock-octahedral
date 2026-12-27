"""Independent addition, small exceptions, transition points and a forced fallback."""

from math import isqrt
from random import Random
from audit import START, POINT, greedy, require
from witness import bound, experiment, solve, verify, four


def oct_sum(i):
    return i + 4*((i-1)*i*(i+1)//6)


def check(n, k, *options):
    result = solve(n, *options)
    terms = result["terms"]
    indices = result["indices"]
    require(result["slots"] == len(indices) == len(terms) == k, (n, "length"))
    require(indices == sorted(indices) and min(indices) >= 0, (n, "indices"))
    require(terms == [oct_sum(i) for i in indices] and sum(terms) == n, (n, "sum"))
    return indices


def small():
    values = [oct_sum(i) for i in range(1, 8)]
    sums = {0}
    for k in range(1, 9):
        sums = {x+y for x in sums for y in values if x+y <= 250}
        if k < 7:
            continue
        misses = set(range(1, 251))-sums
        expected = (85, 250) if k == 7 else (68, 220)
        require((len(misses), max(misses)) == expected, "exceptions")
        for n in range(1, 251):
            indices = check(n, k, k == 8)
            require((min(indices) == 0) == (n in misses), (n, "zero padding"))
        print("PASS", k, "slots, positive exceptions", *expected)


def seven_edges(b4, b7):
    endpoints = [251, 1509, 500000, START+2, POINT, b4]
    endpoints.extend(n for _, _, n in greedy(b4, 3, True))
    for x in endpoints:
        for n in range(x-1, min(x+1, b7)+1):
            check(n, 7)
    check(b7+1, 8)
    for n in (START, START+1, POINT, 10**8, b4-1, b4):
        result = four(n)
        require(len(result) == 4 and min(result) > 0 and
                sum(map(oct_sum, result)) == n, (n, "four slots"))
    print("PASS positive four and seven at transitions")


def eight_edges():
    for x in (221, 14176, 100000, 6013231, 3469810587, 10**13):
        for n in range(x-1, x+2):
            check(n, 8, True)
    for a in (0, 1, 17, 75):
        for c in (31, 33, 57, 91, 93):
            p = (3**a)*729*c
            x = (41*p**3+49)//50
            for n in (x-1, x, x+1):
                check(n, 8, True)
    print("PASS eight at scale boundaries")


def obstacle():
    """Force the simple experiment to miss. This is not a theorem exception."""
    n, period = 0, 1
    for p in range(5, 256, 2):
        if any(p % k == 0 for k in range(2, isqrt(p)+1)):
            continue
        image = {oct_sum(i) % p for i in range(p)}
        miss = next(i for i in range(p) if i not in image)
        n += period*((miss-n)*pow(period, -1, p) % p)
        period *= p
    return n+2*period


def trials():
    rng = Random(3071)
    tests = [x for k in (10**32, 10**44, 10**60, 10**80, 10**100, 10**200)
             for x in (k, k-1, k+1, k+k//7)]
    tests.extend(46900*2**189+i for i in (-1, 0, 1))
    tests.extend(rng.randrange(10**60, 10**65) for _ in range(1000))
    for n in tests:
        terms = experiment(n)
        verify(n, 7, terms)
        require(sum(map(oct_sum, terms)) == n, (n, "trial"))
    n = obstacle()
    require(experiment(n) is None, "expected an inconclusive trial")
    check(n, 8, False, True)
    check(10**100, 7, False, True)
    print("PASS", len(tests), "symmetric seven-term trials and a deliberate fallback")


def negative():
    for n, k, terms in ((1, 7, [1]+[0]*5), (7, 7, [1]*6+[True]), (8, 8, [1.0]*8),
                        (1, 7, [-1, 1, 1, 0, 0, 0, 0]), (250, 7, [1]*7)):
        try:
            verify(n, k, terms)
        except ValueError:
            continue
        raise AssertionError(("accepted invalid input", n, k, terms))
    print("PASS invalid witnesses")


if __name__ == "__main__":
    negative()
    small()
    seven_edges(*bound())
    eight_edges()
    trials()
