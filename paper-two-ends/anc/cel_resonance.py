"""Exact arithmetic at the auxiliary resonance in the proof of Proposition 3.6.

Works in the number field K = Q(l), l = lambda_sharp, the root in (0, 1) of
P(l) = l^4 + 2 l^3 + l^2 - 2 l - 1, which is irreducible over Q.  The script

  * checks that P is the polynomial of l^2 + (l/(1+l))^2 = 1;
  * checks T t^j = 1 + x^j t^j + sum_{i=1}^j (1 - l t)^i for j <= 4 and that
    psi = t^2 + b1 t + b0 satisfies T psi = psi;
  * expands T_{c,0}(gbar + s1 psi + s2) to second order in (s1, s2) directly
    from (3.4)-(3.5) at w = 0, with c scaled out (all s-dependence enters
    through c*s), and reads off N2 = coefficient of s1^2 and N11 = coefficient
    of s1 s2;
  * computes the functionals m (eigenvalue 1, m(t^2) = 1) and e (eigenvalue 2,
    e(1) = 1) on polynomials by the moment recurrence and evaluates
    psi(1), m(N2), e(N11) in K.

An element of K is nonzero if and only if its reduced representative (a
polynomial of degree < 4 in l) is nonzero.  Only the standard library is used.
"""
from fractions import Fraction as Fr
from math import comb

# ---------- the number field K = Q[l]/(P) ----------
P = [Fr(-1), Fr(-2), Fr(1), Fr(2), Fr(1)]  # coefficients of l^0..l^4


def red(a):
    a = list(a) + [Fr(0)] * max(0, 4 - len(a))
    for k in range(len(a) - 1, 3, -1):
        c = a[k]
        if c:
            for i in range(5):
                a[k - 4 + i] -= c * P[i]
    return tuple(a[:4])


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    r = [Fr(0)] * 7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return red(r)


def const(q):
    return (Fr(q), Fr(0), Fr(0), Fr(0))


ZERO, ONE = const(0), const(1)
L = (Fr(0), Fr(1), Fr(0), Fr(0))


def inv(a):
    # solve a*y = 1 via the 4x4 multiplication matrix (Gaussian elimination)
    cols = [mul(a, tuple(Fr(int(i == k)) for i in range(4))) for k in range(4)]
    M = [[cols[k][i] for k in range(4)] + [Fr(int(i == 0))] for i in range(4)]
    for c in range(4):
        p = next(r for r in range(c, 4) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(4):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [v - f * w for v, w in zip(M[r], M[c])]
    return tuple(M[i][4] for i in range(4))


def div(a, b):
    return mul(a, inv(b))


def pw(a, n):
    r = ONE
    for _ in range(n):
        r = mul(r, a)
    return r


def show(a):
    return " + ".join(f"({c})*l^{i}" for i, c in enumerate(a) if c) or "0"


# P irreducible over Q: no root +-1, no factorization (l^2+al+b)(l^2+cl+d), b*d=-1
assert all(sum(P[i] * r**i for i in range(5)) != 0 for r in (1, -1))
# monic integer quadratics: b*d = -1, a + c = 2, a*d + b*c = -2 fix a, c;
# then the l^2 coefficient a*c + b + d must equal 1, which fails
for b, d in ((1, -1), (-1, 1)):
    # a + c = 2 and a*d + b*c = -2 with d = -b: b*(c - a) = -2
    a_, c_ = Fr(2 + 2 * b, 2), Fr(2 - 2 * b, 2)
    assert a_ + c_ == 2 and a_ * d + b * c_ == -2
    assert a_ * c_ + b + d != 1
# P comes from l^2 + (l/(1+l))^2 = 1, i.e. l^2 (1+l)^2 + l^2 - (1+l)^2 = 0
lhs = [Fr(0)] * 5
for i, c in enumerate([0, 0, 1, 2, 1]):
    lhs[i] += c
lhs[2] += 1
for i, c in enumerate([1, 2, 1]):
    lhs[i] -= c
assert lhs == P

x = div(L, add(ONE, L))            # x_sharp = l/(1+l)
assert add(mul(L, L), mul(x, x)) == ONE

# ---------- polynomials in t over K: lists of K elements ----------


def padd(p, q):
    n = max(len(p), len(q))
    p = p + [ZERO] * (n - len(p))
    q = q + [ZERO] * (n - len(q))
    return [add(a, b) for a, b in zip(p, q)]


def pscale(p, a):
    return [mul(c, a) for c in p]


def pmul(p, q):
    r = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = add(r[i + j], mul(a, b))
    return r


def ppow(p, n):
    r = [ONE]
    for _ in range(n):
        r = pmul(r, p)
    return r


def peval(p, a):
    r = ZERO
    for c in reversed(p):
        r = add(mul(r, a), c)
    return r


def pcompose(p, q):  # p(q(t))
    r = [ZERO]
    for c in reversed(p):
        r = padd(pmul(r, q), [c])
    return r


def trim(p):
    while len(p) > 1 and p[-1] == ZERO:
        p = p[:-1]
    return p


one_minus_lt = [ONE, neg(L)]


def T_lin(h):
    """Linearization at the constant solution, c = c_sharp, w = 0:
    Th = h(1) + h(x t) + (1 - l t)(h(1) - h(1 - l t))/(l t)."""
    h1 = peval(h, ONE)
    hx = pcompose(h, [ZERO, x])
    diff = padd([h1], pscale(pcompose(h, one_minus_lt), const(-1)))
    # diff is divisible by t; divide by l t
    assert diff[0] == ZERO
    q = [div(c, L) for c in diff[1:]] or [ZERO]
    return trim(padd(padd([h1], hx), pmul(one_minus_lt, q)))


for j in range(5):
    tj = [ZERO] * j + [ONE]
    expect = padd([ONE], [ZERO] * j + [pw(x, j)])
    for i in range(1, j + 1):
        expect = padd(expect, ppow(one_minus_lt, i))
    assert trim(T_lin(tj)) == trim(expect), j

b1 = div(mul(const(-3), L), sub(add(ONE, L), x))
b0 = sub(const(-3), mul(const(2), b1))
psi = [b0, b1, ONE]
assert trim(T_lin(psi)) == trim(psi)
psi1 = peval(psi, ONE)

# ---------- second-order expansion of T_{c,0} ----------
# Truncated series in (s1, s2): dict {(i, j): polynomial in t}, total degree <= 2.
KEYS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def S(d):
    return {k: trim(d.get(k, [ZERO])) for k in KEYS}


def sadd(a, b):
    return S({k: padd(a[k], b[k]) for k in KEYS})


def smul(a, b):
    r = {k: [ZERO] for k in KEYS}
    for (i, j), p in a.items():
        for (k, l2), q in b.items():
            key = (i + k, j + l2)
            if key in r:
                r[key] = padd(r[key], pmul(p, q))
    return S(r)


def sconst(p):
    return S({(0, 0): p})


def sscale(a, c):
    return S({k: pscale(a[k], c) for k in KEYS})


s1 = S({(1, 0): [ONE]})
s2 = S({(0, 1): [ONE]})

# g = gbar + s1 psi + s2 ; with c scaled out, c(1 - gbar) = l and every
# deviation enters as c*s.  G0 = g(1).
lam = sadd(sconst([L]), sadd(sscale(s1, neg(psi1)), sscale(s2, const(-1))))
xx = sscale(lam, inv(add(ONE, L)))                  # x = lambda e^{-c}
xt = smul(xx, S({(0, 0): [ZERO, ONE]}))              # x t


def psi_of(series_arg):
    r = sconst([ZERO])
    for c in reversed(psi):
        r = sadd(smul(r, series_arg), sconst([c]))
    return r


psi_xt = psi_of(xt)
# g(xt) - gbar = s1 psi(xt) + s2 ; eta1 = e^{-c}(1 + c - c g(xt))
dev = sadd(smul(s1, psi_xt), s2)
eta = sadd(sconst([ONE]), sscale(dev, neg(inv(add(ONE, L)))))
# w = 0: Phi = 1, eta2 = eta1
Q = smul(smul(lam, S({(0, 0): [ZERO, ONE]})), eta)
# Dg = s1 (psi(1) - psi(1 - Q))/Q = s1 (psi'(1) - Q) for quadratic psi
Dg = smul(s1, sadd(sconst([add(const(2), b1)]), sscale(Q, const(-1))))
one_minus_Q = sadd(sconst([ONE]), sscale(Q, const(-1)))
# T - gbar = (G0 - gbar) + (1 + lambda)(1 - eta)/c + (1 - Q) eta Dg
term1 = sadd(sscale(s1, psi1), s2)
term2 = smul(sadd(sconst([ONE]), lam), sscale(dev, inv(add(ONE, L))))
term3 = smul(smul(one_minus_Q, eta), Dg)
Tg = sadd(sadd(term1, term2), term3)

assert trim(Tg[(1, 0)]) == trim(psi)        # linear term in psi: eigenvalue 1
assert trim(Tg[(0, 1)]) == [const(2)]       # constants: eigenvalue 2
N2, N11 = Tg[(2, 0)], Tg[(1, 1)]


# ---------- functionals by the moment recurrence ----------
def functional(b, init, upto):
    f = dict(init)
    for j in range(1, upto + 1):
        if j in f:
            continue
        rhs = mul(const(j + 1), f[0])
        for k in range(1, j):
            rhs = add(rhs, mul(mul(const(comb(j + 1, k + 1)), pw(neg(L), k)), f[k]))
        f[j] = div(rhs, sub(sub(b, pw(x, j)), pw(neg(L), j)))
    return f


def apply(f, p):
    r = ZERO
    for j, c in enumerate(p):
        r = add(r, mul(c, f[j]))
    return r


m = functional(ONE, {0: ZERO, 1: ZERO, 2: ONE}, 4)
e = functional(const(2), {0: ONE}, 4)
# m annihilates (T - I) on polynomials, e annihilates (T - 2)
for j in range(5):
    tj = [ZERO] * j + [ONE]
    assert apply(m, T_lin(tj)) == m[j]
    assert apply(e, T_lin(tj)) == mul(const(2), e[j])

vals = {"psi(1)": psi1, "m(N2)": apply(m, N2), "e(N11)": apply(e, N11)}
print("deg N2 =", len(trim(N2)) - 1, " deg N11 =", len(trim(N11)) - 1)
for k, v in vals.items():
    print(f"{k} = {show(v)}")
    assert v != ZERO
print("PASS: psi(1), m(N2), e(N11) are nonzero in Q(lambda_sharp)")
