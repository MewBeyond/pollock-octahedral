"""Outward-rounded certificates for the inequalities in the paper. Python 3.10+.

Only integer operations are used. Each interval represents [lo/S, hi/S].
No L-value, cusp coefficient or floating-point approximation is an input.
"""
from functools import cache
from math import factorial, gcd, isqrt, prod

S = 10**24


def require(value, label):
    if not value:
        raise ArithmeticError(label)


def ceildiv(a, b):
    return -((-a) // b)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "interval")
        self.lo, self.hi = lo, hi

    def __add__(self, y):
        y = interval(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-interval(y))

    def __rsub__(self, y):
        return interval(y) + (-self)

    def __mul__(self, y):
        y = interval(y)
        products = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(products)//S, ceildiv(max(products), S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        require(y.lo > 0, "positive denominator")
        return self * I(S*S//y.hi, ceildiv(S*S, y.lo))

    def __rtruediv__(self, y):
        return interval(y) / self

    def __pow__(self, k):
        require(type(k) is int and k >= 0, "integer exponent")
        a, r = self, interval(1)
        while k:
            if k & 1:
                r *= a
            k >>= 1
            if k:
                a *= a
        return r

    def __lt__(self, y):
        return self.hi < interval(y).lo

    def __gt__(self, y):
        return interval(y) < self

    def __str__(self):
        def fmt(n):
            m = abs(n)
            return ("-" if n < 0 else "") + f"{m//10**10}.{m%10**10:010d}"
        return f"[{fmt(self.lo//10**14)},{fmt(ceildiv(self.hi,10**14))}]"


def interval(x):
    if isinstance(x, I):
        return x
    require(type(x) is int, "noninteger input")
    return I(S*x, S*x)


def frac(a, b):
    require(type(a) is int and type(b) is int and b > 0, "fraction")
    return I((a*S)//b, ceildiv(a*S, b))


def root(a):
    a = interval(a)
    require(a.lo >= 0, "square root domain")
    return I(isqrt(a.lo*S), isqrt(a.hi*S)+1)


def exp(z):
    z = interval(z)
    require(-S <= z.lo and z.hi <= S, "exp range")
    # Taylor at zero. The absolute remainder is at most e/33!.
    result = interval(1)
    for k in range(32, 0, -1):
        result = 1 + result*z/k
    err = ceildiv(3*S, factorial(33))
    return result + I(-err, err)


def series_log(x):
    # 1 <= x <= 2, |(x-1)/(x+1)| <= 1/3.
    z = (x-1)/(x+1)
    term = z
    result = interval(0)
    for j in range(30):
        result += 2*term/(2*j+1)
        term *= z*z
    return result + I(0, ceildiv(3*S, 61*3**61))


LN2 = series_log(interval(2))


@cache
def log_point(n):
    require(n > 0, "log range")
    k = 0
    while n < S:
        n *= 2
        k -= 1
    while n >= 2*S:
        # Factor out powers of two without rounding n.
        j = (n//S).bit_length()-1
        return series_log(frac(n, S*(1 << j))) + (j+k)*LN2
    return series_log(I(n, n)) + k*LN2


def log(x):
    x = interval(x)
    return I(log_point(x.lo).lo, log_point(x.hi).hi)


def atan_inv(n):
    a = sum(frac((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(25))
    return a + I(-ceildiv(S, 51*n**51), 0)


PI = 16*atan_inv(5) - 4*atan_inv(239)
HALF = frac(1, 2)


def primes(x):
    return [p for p in range(2, x+1) if all(p%d for d in range(2, isqrt(p)+1))]


def maximum(values):
    return I(max(x.lo for x in values), max(x.hi for x in values))


def ch_weight(x, p, k, degree=2):
    a = k*log(p)/log(x)
    return degree*exp(-a/2)*(1-a)/(k*root(p**k))


def weight(x, p):
    v, k, z = p, 1, interval(0)
    while v <= x:
        z += ch_weight(x, p, k)
        v, k = v*p, k+1
    return z


def ch_base(x):
    h = log(x)
    return (sum(weight(x, p) for p in primes(x) if p > 2)
            + 3*log(2/(PI**2))/(4*h) + frac(3, 2)/(h**2)
            + 8*exp(-HALF)/(root(x)*h**2))


def inflation(p, k):
    return (2*log((k+1)/sum(frac(1, p**j) for j in range(k+1)))
            - frac(36, 100)*k*log(p))


def power(n):
    return exp(-log(n)/10)**2/n


def joint_bounds(rows, excess):
    J = frac(7, 10)*log(frac(7, 5))
    require(frac(235, 1000) < J < frac(236, 1000), "integration weight")
    require(frac(43, 100) < power(2) and frac(69, 100) < LN2, "dyadic cutoffs")
    require(3*power(2)*(1+J*LN2)/2 > frac(7, 10) and
            2*power(2)**2*(HALF+J*LN2) > frac(2, 10), "dyadic joint")
    require(LN2 < frac(694, 1000), "logarithm at the origin")
    require(all((a+b)**2 % 19 != (2*a*b) % 19
                for a in range(1,19) for b in range(1,19)), "edge at 19")
    def cost(p):
        return power(p)*(1+J*log(p))
    def credit(p):
        u, k = ch_weight(4000, p, 1), 4*cost(p)
        if u < 2*k:
            return u-u**2/(4*k)
        require(u > 2*k, "quadratic branch")
        return k
    credits = {p: credit(p) for p in primes(4000) if p > 2}
    require(len(credits) == 549, "prime count")
    require(sum(credits.values()) > frac(5308, 1000), "prime savings")
    print("First-power joint savings", sum(credits.values()))
    for p, h, b, w, r, a, d, v0, z, c in rows:
        rho = 2*root(p)/(p+1)
        v, tw = ch_weight(30, p, 1), weight(4000, p)
        left = log(2/(1-rho))-2*v
        require(left < frac(b,100) and log(2/(1+rho)) < frac(35,100)
                and rho > frac(43,100) and cost(p) > frac(d,1000)
                and v > frac(v0,10000) and credits[p] < frac(c,1000),
                "first-power bounds")
        # Maximize a chord minus the quadratic term on 0 <= -u <= 1.
        u0, u1, k = frac(6940-v0,10000), frac(b,100), frac(4*d,1000)
        if u1-u0 < 2*k:
            neg = u0+(u1-u0)**2/(4*k)
        else:
            require(u1-u0 > 2*k, "maximum branch")
            neg = u1-k
        loc = maximum([neg, u0, frac(35,100),
                       frac(694,1000)-frac(66*v0,1000000), 1-frac(v0,10000)])
        print("Bad prime", p, "joint", loc, "twist", tw, "square", excess[p])
        mass = 5 if p == 19 else (p+1)//2
        require(2*log(mass) < frac(h,100) and loc < frac(z,100)
                and tw > frac(w,100) and excess[p] > frac(r,100)
                and log(p) > frac(a,100), "local row")


def window():
    marks = []
    for i in range(41):
        t = 3**((12*i) % 41)
        while t < 2**63:
            t *= 2
        marks.append(t)
    marks.append(2**64)
    require(marks[0] == 2**63 and all(
        x < y and 46900*y**3 <= 50580*x**3
        for x, y in zip(marks, marks[1:])), "scale covering")
    require(150*2**126 >= 10**40, "form threshold")
    threshold = 46900*2**189
    require(10**7/log(threshold) > 70500 and threshold*100 < 368*10**61,
            "log comparison")
    print("First conditional n", threshold)


def main():
    window()
    require(log(PI**3/12) < frac(95, 100), "archimedean factor")
    require(exp(-HALF) < frac(5, 8), "Chandee lambda")
    # The Steinberg contribution at 2 in the untwisted central bound.
    c2 = sum(ch_weight(30, 2, k, 1)/root(2**k) for k in range(1, 5))
    require(c2 < HALF, "dyadic prime sum")
    for x, intercept, slope in [(30, 207, 221), (4000, 952, 91)]:
        c = ch_base(x) + (HALF if x == 30 else 0)
        r = 3/(4*log(x))
        print("Chandee", x, "constant", c, "conductor slope", r)
        require(c < frac(intercept, 100) and r < frac(slope, 1000), "Chandee")
    require(3/(2*log(4000)) < frac(181, 1000), "twist slope")
    # For j>=4 or p>=49 an increase of the exponent cannot increase the excess.
    require(2*log(frac(6, 5)) < frac(36, 100)*log(3), "large j")
    require(2*LN2 < frac(36, 100)*log(49), "large p")
    excess = {p: maximum([inflation(p, j) for j in range(5)])
              for p in primes(48) if p > 2}
    total = sum(excess.values())
    print("Square part, unrestricted odd primes", total)
    require(total < frac(348, 100), "total square loss")
    # p, h+, left endpoint, w-, r-, log p (hundredths), then d-
    # (thousandths), v- (ten-thousandths), z+ (hundredths), c+ (thousandths).
    rows = [(3,139,138,124,83,109,336,6650,38,775),
            (5,220,132,77,60,160,199,3710,65,521),
            (13,390,124,35,31,256,73,935,96,238),
            (19,322,119,25,22,294,49,399,100,171)]
    joint_bounds(rows, excess)
    # Integral comparison after twenty terms for zeta, and for -zeta'.
    z = sum(power(n) for n in range(1, 21))
    zl, zu = z + 5*21*power(21), z + 5*20*power(20)
    z2 = sum(power(n)**2 for n in range(1, 21))
    negprime = (sum(log(n)*power(n) for n in range(1, 21))
                + 5*20*power(20)*(log(20)+5))
    require(zu < frac(561,100) and z2 > frac(137,100)
            and negprime/zl < frac(9,2), "zeta comparisons")
    require(power(2) > frac(43,100) and LN2*power(2)/(1-power(2)) > HALF, "at two")
    h = frac(7,10)*log(frac(7,5))
    adj = log(frac(561,100))+(h-frac(1,5))*log(7410)+h*frac(9,2)+frac(6,100)
    di = (log(frac(56100,137*143))+(h-frac(1,5))*5*log(10)+4*h+frac(2,100))
    print("Adjoint log reciprocal", adj, "small discriminant log reciprocal", di)
    require(adj < frac(317,100) and di < log(13), "edge bounds")
    gamma_upper = sum(frac(1,j) for j in range(1,1001))-log(1000)
    require(12*exp(gamma_upper)/(PI**2) < frac(218,100) and LN2 > frac(69,100),
            "LLS constants")
    def g(y):
        return log(y)-frac(19,100)+1/log(y)+14*log(y)/y
    require(10*log(10) > 23 and 2*log(13) < frac(514,100), "LLS endpoints")
    require(log(131)-frac(19,100) > 4 and frac(2,131*4) < frac(4,1000), "LLS slope")
    for y in (23, 131):
        require(frac(218,100)*g(y) < 13, "LLS endpoint")
    require(log(frac(8*10**40,3705)) > frac(8596,100)
            and frac(8596,100)+2*log(3705) < 131, "baseline")
    # Final log ratio in units of 1/100000.
    upper = 1832200-319*8596
    charges = [1000*(mass+z-tw-sq)+100*c-417*lp
               for _, mass, _, tw, sq, lp, _, _, z, c in rows]
    require(charges == [2047,133380,337048,269502], "final coefficients")
    upper += sum(max(0, x) for x in charges)
    print("Worst log ratio <=", upper, "/ 100000")
    require(upper == -167947, "strict spectral margin")
    # Second proof using only the deleted Euler terms on the character side.
    new_loss = {p: maximum([inflation(p,j)-frac(6*j,100)*log(p) for j in range(5)])
                for p in primes(48) if p > 2}
    profile = {3:6030,5:4160,7:3020,11:2060,13:1610,17:830,19:480}
    for p in new_loss:
        for j in range(5):
            require(10**(6*profile.get(p,0))*((j+1)*p**j)**20000 <=
                    2718281**profile.get(p,0)*sum(p**i for i in range(j+1))**20000*p**(4200*j),
                    "second square multiplier")
    require(sum(new_loss.values()) < frac(182,100) and sum(profile.values()) == 18190,
            "second square loss")
    cuts = {3:60,5:41,13:16,19:4}
    require(all(100*cuts[p] <= profile[p] for p in cuts), "second savings")
    require(sum(power(2)**j/j for j in range(1,5)) > frac(55,100)
            and sum(power(2)**j*LN2 for j in range(1,5)) > HALF, "four deleted powers")
    require(2*(1175+236*4+20) == 4278 and
            950+2070+9520+3170-700-5308+4278+1820 == 15800, "direct constants")
    direct = [1000*(mass+z-tw-cuts[p])+100*(c-2*d)-345*lp
              for p,mass,_,tw,_,lp,d,_,z,c in rows]
    require(direct == [-34305,124100,355880,298870], "direct coefficients")
    bound = 1580000-283*8596+sum(max(0,x) for x in direct)
    require(bound == -73818, "direct margin")
    print("Direct log ratio without LLS <=", bound, "/ 100000")
    N, det = 29640, 59280
    def phi(n):
        return sum(gcd(i,n) == 1 for i in range(1,n+1))
    widths, weighted = 0, 0
    for d in range(1,N+1):
        if N%d == 0:
            num, den = N*phi(d)*phi(N//d), d*phi(N)
            require(num%den == 0, "coset multiplicity")
            widths += num//den
            weighted += (num//den)*prod(gcd(q,d) for q in (30,38,52))
    require(widths == 80640 and weighted == 56*det, "Waibel")
    # Poisson at y0=43/50. The primal tail uses sum k^2*z^k.
    require(3*50**2 > 4*43**2 and 100*PI/43 > frac(73,10), "Poisson height")
    require(exp(frac(73,100))**10 > 1400 and
            50*27*1400*1401 < 1399**3, "Gaussian tail")
    require(N < 4*87**2, "Gaussian integral")
    norm = 4*weighted*frac(50,43)**3*frac(51,50)**2*87
    require(norm < 1890000000, "Waibel norm")
    print("Cosets", widths, "weighted sum", weighted//det,
          "cusp norm squared upper", norm)
    print("PASS")


if __name__ == "__main__":
    main()
