"""Scalar inequalities on the two saved polynomials, in exact rational arithmetic.

P is the profile polynomial of degree 53 listed in low5.js (coefficients of t^i),
within 1e-15 of f in the norm of L(1,2.5) (Proposition 9.1).
H is the saved inverse proposal in tmp120.json (scale 10^94), within 2e-15 of
the Taylor coefficients of h in the weighted norm of radius 7/4 and within
1.1e-15 in the unit norm (Section 6).
Every assertion compares exact fractions.  The printed decimals are diagnostics.
Used in the proofs of Proposition 2.1 and of (G1)-(G3) of Lemma 7.5.
"""
from fractions import Fraction as F
from pathlib import Path
import json, re

anc = Path(__file__).resolve().parent
P = [F(c) for c in re.findall(r'"([^"]+)"', (anc / 'low5.js').read_text()
                               .split('const initialCoefficients = [')[1].split(']')[0])]
H = [F(int(s), 10**94) for s in json.loads((anc / 'tmp120.json').read_text())[0]]
assert len(P) == 54 and len(H) == 120
eps = F('1e-15')          # profile error, values on [0,1]
deps = eps / F('1.5')     # derivative error on [0,1] by Cauchy on |t-1|<=2.5


def ev(c, x, k=0):
    """k-th derivative of the polynomial with coefficients c at x."""
    s = F(0)
    for i in range(len(c) - 1, k - 1, -1):
        m = 1
        for j in range(k):
            m *= i - j
        s = s * x + m * c[i]
    return s


# Proposition 2.1
assert P[0] == 1
S1 = sum(i * abs(c) for i, c in enumerate(P) if i >= 2)
S2 = sum(i * (i - 1) * abs(c) for i, c in enumerate(P) if i >= 3)
print('P1', float(P[1]), 'sum_{i>=2} i|P_i|', float(S1))
print('2P2', float(2 * P[2]), 'sum_{i>=3} i(i-1)|P_i|', float(S2))
assert F('-1.528') < P[1] < F('-1.527')
assert S1 < F('.305')
assert P[1] + S1 + deps < -1                      # f' < -1 on [0,1]
assert S2 < 2 * P[2]                              # P'' > 0 on [0,1]
q0 = ev(P, 1)
print('P(1)', float(q0))
alo, ahi = -q0 - eps, -q0 + eps                   # bracket for a = -f(1)
assert F('.39953528') < alo and ahi < F('.39953529')
assert F('.1596') < alo**2 and ahi**2 < F('.1597')
for x, sgn in [(F('.69283521'), 1), (F('.69283522'), -1)]:
    v = ev(P, x)
    print('P(%s)' % x, float(v))
    assert sgn * v > eps                          # sign of f at x
blo, bhi = 1 / (-P[1] + deps), 1 / (-P[1] - deps)  # beta = -1/f'(0)
print('beta in', float(blo), float(bhi))
assert F('.6544') < blo and bhi < F('.6549')
fQ = 1 + F('-1.528') * F('.1597') - eps            # tangent bound at Q<.1597
print('f(Q) >', float(fQ))
assert fQ > F('.75') and fQ**2 > F('.5625')

# Inputs of (G1)-(G3)
e7 = F('2e-15')                                   # weighted error, radius 7/4
def hval(t, k):
    return ev(H[:100], t, k)

# Error of the k-th derivative of h at |t|<=2: retained modes (radius 7/4 error
# converted to radius 2 with factor (8/7)^99 and 50^k) plus the mixture tail
# |h_n| <= .98(.4)^(n-1), summed exactly to degree 2000 plus a geometric remainder.
def tail(k):
    s = F(0)
    for n in range(100, 2000):
        fall = 1
        for j in range(k):
            fall *= n - j
        s += fall * F('.98') * F('.4')**(n - 1) * 2**(n - k)
    return s + F(1, 10**30)
errs = [e7 * F(8, 7)**99 * 50**k + tail(k) for k in range(3)]
print('derivative errors at radius 2', [float(e) for e in errs])
assert errs[0] < F('1e-6') and errs[1] < F('1e-5') and errs[2] < F('.01')
g2, dg2 = -hval(2, 1), -hval(2, 2)
print('g(2)=-h\'(2)', float(g2), 'g\'(2)=-h\'\'(2)', float(dg2))
assert g2 - errs[1] > F('.615') and dg2 + errs[2] < 0
assert -hval(2, 0) + errs[0] < F('.632')
assert hval(-2, 0) + errs[0] < F('2.695')
# second moment of mu: h0+h1+h2, unit-norm error 1.1e-15 per coefficient
m2 = H[0] + H[1] + H[2] - 3 * F('1.1e-15')
print('h0+h1+h2 >', float(m2))
assert m2 > F('.012')
# first modulus on the slit, at the right end v=.632 of the increasing bound
assert (1 + F('.632')) * (F('.69284') - F('.45') * F('.632') * F('.012'))**2 < F('.94')**4
assert F('.69284') - F('.0108') - F('.0162') * F('.632') > 0
# first modulus on the circle
assert F('2.695') + F('1e-6') < (F('1.646') - F('.004'))**2
assert F('1.52') < F('1.24')**2
# unit norm of the true inverse
nH = sum(abs(c) for c in H)
print('unit norm of H', float(nH))
assert nH < F('1.517') and nH + F('1.1e-15') + F('.98') * F('.4')**119 / F('.6') < F('1.52')
print('PASS reductions')
