"""Validated inequalities for the continuation of the quadratic free-scale germ.

Ancillary file of the paper "Hypertranscendence of the Feigenbaum fixed point",
Section 8.4 (Proposition 8.5 and its proof).  Run as

    python -I continuation.py > continuation.out

The script uses only the Python standard library.  It
  1. computes the exact Taylor coefficients of the free-scale germ f(t;2,a),
     E(2,a) through a^28 by the recursion of Proposition 8.1;
  2. forms the seed H_0 on the dyadic grid 2^-90 in the variables
     w = a/(2/5), v = (t-1)/3;
  3. certifies the inequalities (C1)-(C4) of Section 8.4 for the operator G
     in the bivariate Wiener algebra, with every omitted or rounded term
     charged to an absolute error;
  4. checks the scalar inequalities of the contraction argument on the
     ball of radius r = 1/5000 with exact fractions;
  5. checks the comparison with Lanford's fixed point (Bull. AMS 6 (1982),
     Section 4, Remark 2 and Table 1), the simple zero and the Taylor sections.
Every assertion uses exact integers or fractions.  Printed decimals are for
display only.  A complete run ends with the line "PASS".
"""

from fractions import Fraction
from math import comb

# ---------------------------------------------------------------------------
# 1. Exact Taylor coefficients of f(t;2,a) in b = a/4.
#    The coefficients of b^n t^m are integers (checked below by exact division).
# ---------------------------------------------------------------------------

K = 28           # parameter degree of the seed
NY = 32          # spatial truncation in v
NW = 39          # parameter truncation in w


def series_mul(p, q, nmax):
    """Product of two univariate integer series (lists), truncated at nmax."""
    out = [0] * (nmax + 1)
    for i, x in enumerate(p[:nmax + 1]):
        if x:
            for j, y in enumerate(q[:nmax + 1 - i]):
                out[i + j] += x * y
    return out


def series_inv(p, nmax):
    """Inverse of an integer series with constant term +1 or -1."""
    assert p[0] in (1, -1)
    out = [0] * (nmax + 1)
    out[0] = p[0]
    for n in range(1, nmax + 1):
        s = sum(p[i] * out[n - i] for i in range(1, min(n, len(p) - 1) + 1))
        out[n] = -s * p[0]
    return out


def bmul(A, B, nmax):
    """Product of bivariate integer polynomials {(n, m): c} in (b, t),
    truncated at b-degree nmax."""
    out = {}
    for (n1, m1), c1 in A.items():
        if n1 > nmax:
            continue
        for (n2, m2), c2 in B.items():
            n = n1 + n2
            if n <= nmax:
                key = (n, m1 + m2)
                out[key] = out.get(key, 0) + c1 * c2
    return {k: v for k, v in out.items() if v}


def badd(A, B):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def taylor_coefficients(order):
    """Formal solution of f(0)=1, f(1)=-a, f(f(xt)^2)=-a f(t), x=aE,
    f = 1-t at a = 0, with a = 4b.  Returns the integer coefficients of
    b^n t^m (n <= order) and of E = sum E_n a^n as fractions."""
    N = {}                                   # spatial degrees >= 2
    for it in range(order + 2):
        nb = min(it + 1, order)              # T is exact through b^(it+1)
        nn = nb + 1                          # numerator through b^(nb+1)
        N1 = [0] * (nn + 1)                  # N(1)
        dN1 = [0] * (nn + 1)                 # N'(1)
        for (n, m), c in N.items():
            if n <= nn:
                N1[n] += c
                dN1[n] += m * c
        f1 = [-x for x in N1]
        f1[0] -= 1
        f1[1] -= 4                           # slope from f(1) = -a = -4b
        k = [f1[n] + dN1[n] for n in range(nn + 1)]      # f'(1)
        x = [0] + [-2 * c for c in series_inv(k, nn)][:nn]  # x = -2b/k
        cols = {0: [1] + [0] * nn, 1: f1}
        for (n, m), c in N.items():
            if n <= nn:
                cols.setdefault(m, [0] * (nn + 1))[n] += c
        deg = max(cols)
        # f(xt) = sum_m f_m x^m t^m
        fxt = {}
        xp = [1] + [0] * nn
        for m in range(deg + 1):
            if m:
                xp = series_mul(xp, x, nn)
            if m in cols:
                prod = series_mul(cols[m], xp, nn)
                for n, c in enumerate(prod):
                    if c:
                        fxt[(n, m)] = c
        U = bmul(fxt, fxt, nn)
        U[(0, 0)] = U.get((0, 0), 0) - 1
        U = {kk: v for kk, v in U.items() if v}
        assert all(n >= 1 for (n, m) in U)
        # divided derivatives of f at 1
        D = []
        for l in range(deg + 1):
            s = [0] * (nn + 1)
            for m, col in cols.items():
                if m >= l:
                    for n in range(nn + 1):
                        s[n] += comb(m, l) * col[n]
            D.append(s)
        # numerator f(1+U) by Horner in U (U = O(b), so l <= nn suffices)
        L = min(deg, nn)
        num = {(n, 0): c for n, c in enumerate(D[L]) if c}
        for l in range(L - 1, -1, -1):
            num = badd(bmul(num, U, nn), {(n, 0): c for n, c in enumerate(D[l]) if c})
        newN = {}
        for (n, m), c in num.items():
            if n == 0:
                assert c == 0
                continue
            assert c % 4 == 0                 # division by a = 4b is exact
            if m >= 2 and n - 1 <= nb:
                newN[(n - 1, m)] = -c // 4
        stable = (newN == N)
        N = newN
    assert stable                             # the last step reproduced N
    kinv = series_inv(k, order)
    E = [Fraction(-kinv[n], 2) / 4 ** n for n in range(order + 1)]   # E = -1/(2k)
    full = {(0, 0): 1}
    for n, c in enumerate(f1[:order + 1]):
        if c:
            full[(n, 1)] = c
    for (n, m), c in N.items():
        if n <= order:
            full[(n, m)] = c
    return full, E


coef, Eser = taylor_coefficients(K)
assert all(m <= n + 1 for (n, m) in coef)     # spatial degree bound of Prop. 8.1
print('Taylor coefficients of f(t;2,a) through a^%d computed' % K)
print('E(2,a) = ' + ' + '.join('(%s) a^%d' % (Eser[n], n) for n in range(5)) + ' + ...')
assert Eser[:4] == [Fraction(1, 2), Fraction(-3, 8), Fraction(7, 16), Fraction(-31, 64)]
fval1 = [sum(c for (n, m), c in coef.items() if n == nn) for nn in range(K + 1)]
assert fval1[0] == 0 and fval1[1] == -4 and all(v == 0 for v in fval1[2:])   # f(1) = -a
assert all(coef.get((n, 0), 0) == (1 if n == 0 else 0) for n in range(K + 1))  # f(0) = 1
# order bound for d = 2: [t^i] f has a-order >= i + ceil(i/2) - 2 (Lemma 11.1)
assert all(n >= m + (m + 1) // 2 - 2 for (n, m) in coef if m >= 2)
assert coef[(1, 2)] == 1            # [t^2] f = a/4 + O(a^2), i.e. b + O(b^2)

# ---------------------------------------------------------------------------
# 2. Polynomial enclosures in the bivariate Wiener algebra in (w, v).
#    A coefficient c is stored as the integer floor(c * 2^90); the field e
#    bounds the Wiener norm of everything omitted or rounded, in units 2^-90.
# ---------------------------------------------------------------------------

F = 90
UNIT = 1 << F
BYTES = 26
BASE = 1 << (BYTES * 8)
HALF = BASE // 2


def ceil(x, y=UNIT):
    return -(-x // y)


def make(x):
    x = Fraction(x) * UNIT
    return x.numerator // x.denominator


def scaled(a):
    return a / UNIT


class P:
    def __init__(self, terms=None, e=0):
        self.c = {k: x for k, x in (terms or {}).items() if x}
        self.e = e
        self.n = sum(abs(x) for x in self.c.values())
        self.nw = max((i for i, j in self.c), default=0)
        self.ny = max((j for i, j in self.c), default=0)
        self.cache = {}

    def bound(self):
        return self.n + self.e

    def pack(self, s):
        if s not in self.cache:
            sz = (self.nw * s + self.ny + 1) * BYTES
            pos = bytearray(sz)
            neg = bytearray(sz)
            for (i, j), a in self.c.items():
                offset = (i * s + j) * BYTES
                storage = pos if a > 0 else neg
                storage[offset:offset + BYTES] = abs(a).to_bytes(BYTES, 'little')
            self.cache[s] = int.from_bytes(pos, 'little') - int.from_bytes(neg, 'little')
        return self.cache[s]

    def __add__(self, y):
        if not isinstance(y, P):
            y = Q(y)
        z = self.c.copy()
        for k, v in y.c.items():
            z[k] = z.get(k, 0) + v
        return P(z, self.e + y.e)
    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.c.items()}, self.e)

    def __sub__(self, y):
        return self + -y

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int):
            return P({k: v * y for k, v in self.c.items()}, self.e * abs(y))
        s = self.ny + y.ny + 1
        d = self.nw + y.nw
        assert self.n * y.n < HALF
        z = self.pack(s) * y.pack(s)          # Kronecker substitution, exact
        co, err = unpack(z, s, d)
        err += ceil(self.e * y.n + y.e * self.n + self.e * y.e)
        return P(co, err)
    __rmul__ = __mul__

    def div_w(self):
        assert all(i > 0 for i, j in self.c)
        return P({(i - 1, j): v for (i, j), v in self.c.items()}, self.e)

    def weighted(self):
        return scaled(self.bound())


def unpack(total, s, d, ny=NY):
    """Balanced digits of the exact product; coefficients beyond the
    truncation and the rounding to the grid go to the error."""
    bits = (d + 1) * s * BYTES * 8
    buf = (total & ((1 << bits) - 1)).to_bytes(bits // 8, 'little')
    carry = 0
    error = 0
    c = {}
    for h in range((d + 1) * s):
        digit = int.from_bytes(buf[h * BYTES:(h + 1) * BYTES], 'little') + carry
        if digit >= HALF:
            digit -= BASE
            carry = 1
        else:
            carry = 0
        if digit:
            i, j = divmod(h, s)
            if i > NW or j > ny:
                error += abs(digit)
            else:
                value = digit // UNIT
                if value:
                    c[i, j] = value
                error += digit - value * UNIT
    return c, ceil(error)


def Q(x):
    x = Fraction(x) * UNIT
    a = x.numerator // x.denominator
    return P({(0, 0): a}, int(x != a))


def inverse(c):
    """Enclosure of 1/c for a parameter series c, by a polynomial candidate
    and the geometric series remainder."""
    assert c.ny == 0
    a = [c.c.get((i, 0), 0) for i in range(NW + 1)]
    v = [UNIT * UNIT // a[0]]
    for n in range(1, NW + 1):
        v.append(-sum(a[i] * v[n - i] for i in range(1, n + 1)) // a[0])
    h = P({(i, 0): x for i, x in enumerate(v)})
    eta = (1 - h * c).bound()
    assert eta < UNIT
    h.e = ceil(eta * h.n, UNIT - eta)
    return h


def horner(U, V):
    s = P()
    for c in U[::-1]:
        s = s * V + c
    return s


def proj(Z):
    """The projection onto spatial degrees >= 2."""
    return P({(i, j): v for (i, j), v in Z.c.items() if j >= 2}, Z.e)


def scale(p, n, d=1):
    """Multiplication by the rational n/d with outward error."""
    z = {k: n * a // d for k, a in p.c.items()}
    e = ceil(abs(n) * p.e + sum(n * a - d * z[k] for k, a in p.c.items()), d)
    return P(z, e)


v = P({(0, 1): UNIT})
w = P({(1, 0): UNIT})
t = 1 + 3 * v
a = scale(w, 2, 5)
rho = Fraction(2, 5)

# Seed H_0: spatial degrees 2..32 of f(1+3v), parameter degrees 0..28,
# rounded down to the grid.
seed = []
for j in range(2, NY + 1):
    row = {}
    for n in range(K + 1):
        c = sum(comb(m, j) * Fraction(coef.get((n, m), 0), 4 ** n) for m in range(j, n + 2))
        c = c * 3 ** j * rho ** n
        row[n, 0] = make(c)
    seed.append(P(row))


def evalseed(H):
    k = -(1 + a) + sum(scale(h, (-1) ** j, 3 ** j) for j, h in enumerate(H, 2))
    coeff = [-a, 3 * k] + H
    x = scale(a * inverse(k), -1, 2)
    Y = scale(x * t - 1, 1, 3)
    B = horner(coeff, Y)
    Z = scale(B * B - 1, 1, 3)
    # Exact constant terms at w = 0: B = 1 and Z = 0 by the normalization.
    B = P({(0, 0): UNIT, **{(i, j): b for (i, j), b in B.c.items() if i}}, B.e)
    Z = P({(i, j): b for (i, j), b in Z.c.items() if i}, Z.e)
    coeffprime = [j * c for j, c in enumerate(coeff) if j]
    FY = horner(coeffprime, Y)
    FZ = horner(coeffprime, Z)
    return coeff, x, k, B, Y, Z, FY, FZ


coeff, x, k, B, Y, Z, FY, FZ = evalseed(seed)


def T_raw(C, Z):
    raw = proj(horner(C, Z))
    omitted = sum(abs(b) for (i, j), b in raw.c.items() if not i)
    raw = P({(i, j): b for (i, j), b in raw.c.items() if i}, raw.e + omitted)
    return scale(raw.div_w(), -5, 2)


seedjoint = P({(n, j): val for j, h in enumerate(seed, 2) for (n, _), val in h.c.items()})
T0 = T_raw(coeff, Z)
res = T0 - seedjoint
print('(C1) residual |G(H_0) - H_0| < %.10e' % res.weighted())
print('(C3) |1/k_0| %.10f  |x_0| %.10f  |beta_0| %.10f  |y_0| %.10f  |zeta_0| %.10f' % (
    inverse(k).weighted(), x.weighted(), B.weighted(), Y.weighted(), Z.weighted()))

# ---------------------------------------------------------------------------
# 3. The derivative Lambda = DG(H_0): the finite block Lambda_24 on columns
#    v^j, 2<=j<=24, and the bound on Lambda - Lambda_24.  Lambda_24 is the
#    numerical block: the polynomial centers of the column enclosures, output
#    degrees 2..24 in v.  Column enclosure errors, output degrees above 24 and
#    all columns j >= 25 are counted in Lambda - Lambda_24.
# ---------------------------------------------------------------------------
M = 24
xin = -x * inverse(k)
YP = [P({(0, 0): UNIT})]
ZP = [P({(0, 0): UNIT})]
for j in range(M):
    YP.append(YP[-1] * Y)
    ZP.append(ZP[-1] * Z)
columns = [None, None]
for j in range(2, M + 1):
    h = Fraction((-1) ** j, 3 ** j)
    dy = scale(xin * t, h.numerator, 3 * h.denominator)
    db = YP[j] + scale(Y, 3 * h.numerator, h.denominator) + FY * dy
    dz = scale(B * db, 2, 3)
    raw = proj(ZP[j] + scale(Z, 3 * h.numerator, h.denominator) + FZ * dz)
    omitted = sum(abs(b) for (i, l), b in raw.c.items() if not i)
    raw = P({(i, l): b for (i, l), b in raw.c.items() if i}, raw.e + omitted)
    columns.append(scale(raw.div_w(), -5, 2))
amax = max(sum(abs(val) for (kk, l), val in col.c.items() if l <= M) for col in columns[2:])
epslo = max(col.e + sum(abs(val) for (kk, l), val in col.c.items() if l > M) for col in columns[2:])


def strictfrac(p):
    return Fraction(p.bound(), UNIT)


def high_tail(l):
    norm = strictfrac
    h = Fraction(1, 3 ** l)
    db = norm(Y) ** l + (3 * norm(Y) + norm(FY) * norm(xin) * norm(t) / 3) * h
    dz = 2 * norm(B) * db / 3
    return (norm(Z) ** l + 3 * norm(Z) * h + norm(FZ) * dz) * Fraction(5, 2)


assert Y.bound() < UNIT and Z.bound() < UNIT
epsmax = max(Fraction(epslo, UNIT), high_tail(M + 1))
print('(C2) |Lambda_24| %.10f  |Lambda - Lambda_24| < %.10f' % (scaled(amax), float(epsmax)))
matrix = [[P({(kk, 0): val for (kk, l), val in columns[j].c.items() if i == l})
           for j in range(2, M + 1)] for i in range(2, M + 1)]
pa = [[aij.pack(1) for aij in row] for row in matrix]
assert (M - 1) * amax ** 2 < HALF
square = 0
for j in range(M - 1):
    rowsum = 0
    for i in range(M - 1):
        z = sum(pa[i][l] * pa[l][j] for l in range(M - 1))
        cc, error = unpack(z, 1, 2 * NW)
        rowsum += sum(abs(val) for val in cc.values()) + error
    square = max(square, rowsum)
bound2 = Fraction(square, UNIT) + 2 * Fraction(amax, UNIT) * epsmax + epsmax ** 2
print('(C2) |Lambda_24^2| %.10f  |Lambda^2| < %.10f' % (scaled(square), float(bound2)))

# (C1)-(C3) of Section 8.4
assert Fraction(res.bound(), UNIT) < Fraction(1292, 100000000)
assert Fraction(amax, UNIT) < Fraction('2.230')
assert epsmax < Fraction('.0349')
assert Fraction(square, UNIT) < Fraction('.4824')
assert bound2 < Fraction('.640')
# the displayed inequality of Section 8.4 from the printed (C2) bounds
assert Fraction('.4824') + 2 * Fraction('2.230') * Fraction('.0349') + Fraction('.0349') ** 2 < Fraction('.640')
normL = Fraction('2.265')                 # |L| <= |A| + |L - A|
assert Fraction('2.230') + Fraction('.0349') < normL
# (C4): seed bounds
assert strictfrac(inverse(k)) < Fraction('1.554683')
assert strictfrac(B) < Fraction('2.028056')
assert strictfrac(Y) < Fraction('.747916')
assert strictfrac(Z) < Fraction('.824100')
H2 = lambda s: sum(j * (j - 1) * strictfrac(c) * s ** (j - 2) for j, c in enumerate(coeff) if j >= 2)
H1 = lambda s: sum(j * strictfrac(c) * s ** (j - 1) for j, c in enumerate(coeff) if j >= 1)
for s, f1b, f2b in [(Fraction('.749'), '7.504', '6.985'), (Fraction('.826'), '8.071', '7.757')]:
    assert H1(s) < Fraction(f1b) and H2(s) < Fraction(f2b)
print('(C1)-(C3) passed')

# ---------------------------------------------------------------------------
# 4. Scalar inequalities on the ball |H - H_0| <= r (exact fractions).
# ---------------------------------------------------------------------------
r = Fraction(1, 5000)
kinv = Fraction('1.554683') / (1 - Fraction('1.554683') * r / 9)
assert kinv < Fraction('1.555')
kinv = Fraction('1.555')
xn = rho * kinv / 2                                   # |x| <= |a| |1/k| / 2
Y1 = Fraction(4, 3) * xn * kinv / 9                    # first derivative of Y
Y2 = Fraction(4, 3) * rho * kinv ** 3 / 81             # second derivative of Y
assert Y1 < Fraction('.072') and Y2 < Fraction('.025')
Y1, Y2 = Fraction('.072'), Fraction('.025')
assert Fraction('.747916') + Y1 * r < Fraction('.749')
sY, sZ = Fraction('.749'), Fraction('.826')
# majorants of F' and F'' at the two radii, on the ball
F1Y = Fraction('7.504') + r * ((1 - sY) ** -2 + Fraction(1, 3))
F1Z = Fraction('8.071') + r * ((1 - sZ) ** -2 + Fraction(1, 3))
F2Y = Fraction('6.985') + 2 * r * (1 - sY) ** -3
F2Z = Fraction('7.757') + 2 * r * (1 - sZ) ** -3
assert F1Y < Fraction('7.52') and F1Z < Fraction('8.09')
assert F2Y < Fraction('7.1') and F2Z < Fraction('7.9')
F1Y, F1Z, F2Y, F2Z = Fraction('7.52'), Fraction('8.09'), Fraction('7.1'), Fraction('7.9')
# derivative and value of the variation h(z) + 3 eta z, in units of |h|
dvarY = max(j * sY ** (j - 1) for j in range(2, 60)) + Fraction(1, 3)
dvarZ = max(j * sZ ** (j - 1) for j in range(2, 60)) + Fraction(1, 3)
assert dvarY < Fraction('2.1') and dvarZ < Fraction('2.7')
assert all(j * sZ ** (j - 1) < 2 for j in range(60, 200))       # the maximum is attained early
dvarY, dvarZ = Fraction('2.1'), Fraction('2.7')
varY = sY ** 2 + sY / 3
B1 = varY + F1Y * Y1
B2 = 2 * dvarY * Y1 + F2Y * Y1 ** 2 + F1Y * Y2
assert B1 < Fraction('1.36') and B2 < Fraction('.53')
B1, B2 = Fraction('1.36'), Fraction('.53')
Bn = Fraction('2.028056') + B1 * r
assert Bn < Fraction('2.030')
Bn = Fraction('2.030')
Z1 = 2 * Bn * B1 / 3
Z2 = (2 * B1 ** 2 + 2 * Bn * B2) / 3
assert Z1 < Fraction('1.85') and Z2 < Fraction('1.96')
Z1, Z2 = Fraction('1.85'), Fraction('1.96')
assert Fraction('.824100') + Z1 * r < sZ
D2T = Fraction(5, 2) * (2 * dvarZ * Z1 + F2Z * Z1 ** 2 + F1Z * Z2)
assert D2T < 133
contraction = bound2 + (1 + normL) * 133 * r
assert contraction < Fraction('.727')
displacement = (1 + normL) * Fraction(res.bound(), UNIT)
assert displacement < (1 - Fraction('.727')) * r
print('ball: |D^2 G| < %.6f < 133, |D G#| < %.6f < .727, displacement %.4e < %.4e'
      % (float(D2T), float(contraction), float(displacement), float((1 - Fraction('.727')) * r)))
print('scalar Wiener norm of E(2,.) on |a| <= 2/5 at most %s < .778' % (kinv / 2))
assert kinv / 2 < Fraction('.778')

# ---------------------------------------------------------------------------
# 5. Lanford's fixed point, the simple zero and the Taylor sections.
# ---------------------------------------------------------------------------
# Lanford (1982), Table 1: the constant 1 and the first 20 coefficients,
# rounded to twelve significant digits (rounding below |c_m| 10^-10).
Lanford20 = list(map(Fraction, '''
1 -1.52763299704 .104815194787 .0267056705252 -.00352740966091
.0000816009665475 .0000252850842340 -2.55631716628e-6 -9.65127155089e-8
2.81934639745e-8 -2.77305116080e-10 -3.02842702213e-10 2.67058928075e-11
9.96229164103e-13 -3.62420298290e-13 2.17965774483e-14 1.52923289948e-15
-3.18472878995e-16 1.13467210621e-17 1.88167605683e-18 -2.27561256463e-19
'''.split()))
# Upper bounds for the magnitudes of the remaining entries 21..40 of Table 1.
Lanfordtail = list(map(Fraction, '''
1e-21 2.1e-21 1.3e-22 1.1e-23 1.9e-24 2.6e-26 1.6e-26 1.3e-27 5.6e-29 1.6e-29
5.1e-31 1.1e-31 1.1e-32 5.3e-34 1.8e-34 1.4e-35 1.9e-38 8.1e-38 6.3e-39 1.8e-40
'''.split()))
lanfordrounderr = sum(Fraction('1e-10') * abs(c) * 4 ** m for m, c in enumerate(Lanford20[1:], 1))
lanfordtailerr = sum(c * 4 ** m for m, c in enumerate(Lanfordtail, 21))
assert lanfordrounderr + lanfordtailerr < Fraction('1e-7')
aL = -sum(Lanford20)
daL = sum(Fraction('1e-10') * abs(c) for c in Lanford20[1:]) + sum(Lanfordtail) + Fraction('1.5e-23')
assert Fraction('.39953528') < aL - daL
assert aL + daL < Fraction('.39953529')
# |f_L'(0) - (table slope)| <= 1.5e-23/1.5 by Cauchy on |t| <= 1.5, so f_L'(0) != 0
assert abs(Lanford20[1]) > Fraction('1.5e-23') / Fraction('1.5') + Fraction('1e-10')


def at(p, b, derivative=0):
    return sum(Fraction(c, UNIT) * b ** (kk - derivative) * (kk if derivative else 1)
               for (kk, m), c in p.c.items() if kk >= derivative)


a0 = Fraction('.3995355')
w0 = a0 / rho
profile_diff = sum(abs(at(h, w0) - sum(comb(m, j) * c * 3 ** j for m, c in enumerate(Lanford20) if m >= j))
                   for j, h in enumerate(seed, 2))
Hder = sum(Fraction(kk * abs(hc), UNIT) / rho for h in seed for (kk, m), hc in h.c.items())
assert Hder < 20
cauchy = Fraction('5e-7') * Fraction(9, 25) / Fraction(2, 5)     # = 4.5e-7
bound_lanford = profile_diff + Hder * Fraction('5e-7') + lanfordrounderr + lanfordtailerr + cauchy
print('(C4) Lanford scale bracket (%.14f, %.14f), (C4a) distance %.6e < 1.66e-5'
      % (float(aL - daL), float(aL + daL), float(bound_lanford)))
assert bound_lanford < Fraction('1.66e-5')
assert bound_lanford < r
# derivative of k_0 on J = [.399535, .399536]
k0 = -(1 + scale(w, 2, 5)) + sum(scale(h, (-1) ** j, 3 ** j) for j, h in enumerate(seed, 2))
assert Fraction(k0.e, UNIT) * (K + 1) ** 2 / rho ** 2 < Fraction('1e-20')
k0x = at(k0, w0)
d0x = at(k0, w0, 1) / rho
d2_upper = sum(Fraction(kk * (kk - 1) * abs(c), UNIT) / rho ** 2 for (kk, m), c in k0.c.items() if kk >= 2)
d1_upper = sum(Fraction(kk * abs(c), UNIT) / rho for (kk, m), c in k0.c.items())
assert Fraction('-1.252') < k0x - d1_upper * Fraction('5e-7') - Fraction('1e-20')
assert k0x + d1_upper * Fraction('5e-7') + Fraction('1e-20') < Fraction('-1.251')
assert Fraction('-.60') < d0x - d2_upper * Fraction('5e-7') - Fraction('1e-20')
assert d0x + d2_upper * Fraction('5e-7') + Fraction('1e-20') < Fraction('-.1')
cauchy_k = (r / 9) / (Fraction('.4') - Fraction('.399536'))
assert cauchy_k < Fraction('.049')
print('(C4b) on J: -1.252 < k_0 < -1.251, -0.60 < k_0\' < -0.1; |k\' - k_0\'| < %.5f < .049' % float(cauchy_k))
# endpoint distances of a_* from J
assert aL - daL - Fraction('.399535') > Fraction('2.8e-7')
assert Fraction('.399536') - (aL + daL) > Fraction('7.1e-7')
# Taylor sections of degree N >= 15000
N = 15000
q = Fraction('.399536') / rho
assert q * (N + 2) < N + 1
assert Fraction('.778') * q ** (N + 1) < Fraction('2e-7')
assert Fraction('.778') * (N + 1) * q ** N / rho < Fraction('.01')
print('Taylor section bounds at N = %d passed' % N)
print('PASS')
