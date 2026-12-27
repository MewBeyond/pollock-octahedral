"""Numerical diagnostic only. No result or analytic bound uses these comparisons."""
from fractions import Fraction as Q
from math import exp, fsum, isqrt, pi, sqrt


def need(ok, tag):
    if not ok:
        raise ArithmeticError(str(tag))


def level20(n):
    # q times the product of (1-q^(2m))^2 (1-q^(10m))^2.
    a = [0, 1] + [0]*(n-1)
    for step in [2, 10]*2:
        for i in range(step, n, step):
            for j in range(n, i, -1):
                a[j] -= a[j-i]
    return a


def trace26(p):
    if p == 2:
        return 1
    if p == 13:
        return -1
    # y^2 + (x+1)y = x^3 - x^2 - 3x + 3
    leg = [-1]*p
    for j in range(1, p):
        leg[j*j % p] = 1
    leg[0] = 0
    return -sum(leg[((x+1)**2 + 4*(x**3 - x*x - 3*x + 3)) % p] for x in range(p))


def level26(n):
    a = [0, 1]+[0]*(n-1)
    prime = [True]*(n+1)
    for p in range(2, n+1):
        if prime[p]:
            b = trace26(p)
            for j in range(1, n//p+1):
                a[p*j] = a[j]*b
                if j % p == 0 and p not in [2, 13]:
                    a[p*j] -= p*a[j//p]
                prime[p*j] = False
    return a


def adjoint(a, lev, top):
    # Multiplicative coefficients of Ad(f) in unitary normalization.
    b = [Q(0), Q(1)] + [Q(0)]*(top-1)
    prime = [True]*(top+1)
    for p in range(2, top+1):
        if prime[p]:
            trace = Q(a[p]**2, p)-1
            for j in range(1, top//p+1):
                prime[p*j] = False
                if lev % p == 0:
                    b[p*j] = (-1 if lev == 20 and p == 2 else Q(1,p)) * b[j]
                else:
                    b[p*j] = trace*b[j]
                    if j % p == 0:
                        b[p*j] -= trace*b[j//p]
                    if j % (p*p) == 0:
                        b[p*j] += b[j//(p*p)]
    return b


def quadratic(num, den):
    if den % 2 == 0:
        return 0
    s = 1
    num %= den
    while num:
        while num % 2 == 0:
            num //= 2
            if den % 8 in (3, 5):
                s = -s
        if num % 4 == den % 4 == 3:
            s = -s
        num, den = den % num, num
    return s if den == 1 else 0


def value_adj(a, level, top, steps):
    c = 2*pi**1.5/(10 if level == 20 else 26)
    b = adjoint(a, level, top)

    def summand(n):
        u = n*c

        def kernel(t):
            return exp(-t*t-u/t)*(4+2*t/u)

        return float(b[n])*fsum(kernel(i/steps) for i in range(1,10*steps))/steps

    return c*fsum(summand(n) for n in range(1,top+1))


def sphere(w):
    m = isqrt(w)
    for x in range(-m, m+1):
        n = isqrt(w-x*x)
        for y in range(-n, n+1):
            r = w-x*x-y*y
            z = isqrt(r)
            if z*z == r:
                yield x, y, z
                if z:
                    yield x, y, -z


def rotate(r, u, v, k):
    # Pure part of (r-u) v (r+u) with u,v pure and norm(r+u) = k.
    dot = sum(x*y for x, y in zip(u, v))
    return tuple((2*r*r-k)*v[j] + 2*dot*u[j]
                 - 2*r*(u[j-2]*v[j-1]-u[j-1]*v[j-2]) for j in range(3))


def compare_translates(level, w, mark, mass, coeffs):
    base = list(sphere(w))
    need(base and all(any(x % mark == 0 for x in v) for v in base), 'seed class')
    v = base[0]
    tests = (1, 3, 7, 9, 11, 17, 21, 27, 33, 49, 63, 77, 81, 121, 147, 243, 343)
    for k in tests:
        total = hits = 0
        m = isqrt(k)
        for r in range(-m, m+1):
            for u in sphere(k-r*r):
                y = rotate(r, u, v, k)
                need(sum(z*z for z in y) == w*k*k, 'norm')
                total += 1
                hits += any(x % mark == 0 for x in y)
        sigma = sum(d for d in range(1,k+1) if k % d == 0)
        need(total == 8*sigma, (k,total,sigma))
        need((Q(hits,total)-mass)/(1-mass) == Q(coeffs[k],sigma),
             (level,k,hits,total,coeffs[k]))
    print('PASS',level,len(tests),'translation tests with exact fractions')


def center(a, base, eta, nmax, y):
    # Split the two Mellin integrals at reciprocal points.
    scale = 2*pi/base
    return fsum(a[n]*eta(n)*(exp(-scale*n*y)+exp(-scale*n/y))/n
                for n in range(1, nmax+1))


def run():
    for lev, w, mark, mass, first, make in (
            (20, 10, 10, Q(1,3), (1,0,-2,0,-1,0,2,0,1), level20),
            (26, 13, 13, Q(3,7), (1,1,-3,1,-1,-3,1,1,6), level26)):
        a = make(625)
        need(tuple(a[1:10]) == first, (lev, a[:10]))
        compare_translates(lev, w, mark, mass, a)
        disc = 4*w
        p = 5 if lev == 20 else 13
        need(a[p] == -1, 'Atkin-Lehner sign at the odd prime')

        def eta(n):
            return quadratic(-w,n)

        chi = -pi*sum(n*eta(n) for n in range(1,disc))/disc**1.5
        need(abs(chi*sqrt(disc)/pi-2) < 1e-12, 'character value')
        target = (1-mass)/mass
        answer = []
        for top, steps, split in [(450, 180, 1.0), (600, 280, 1.25)]:
            base = center(a, sqrt(lev), lambda n: 1, top, split)
            twist = center(a, disc, eta, top, split)
            adj = value_adj(a, lev, top, steps)
            need(min(base, twist, adj) > 0, 'nonzero sample values')
            rhs = pi**3/(12*sqrt(disc))*base*twist/(adj*chi**2)*2*(1+1/p)
            answer.append((base, twist, adj, rhs))
            need(abs(rhs-float(target)) < 1e-11, (lev, rhs, target))
        need(all(abs(x-y) < 1e-11 for x, y in zip(*answer)), 'stability')
        print('PASS',lev,'numerical comparison, P^2',target,'vs',format(rhs,'.13g'))


if __name__ == '__main__':
    run()
