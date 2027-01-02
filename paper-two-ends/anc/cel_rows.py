"""Rows at the real resonances of the affine family (Computer-assisted Proposition
pr:celrows of the paper).

For every even m with 2 <= m <= 254 this script isolates the root l = l_m in (0,1) of
l^m + (l/(1+l))^m = 1 in ball arithmetic, forms the kernel polynomial P of degree m with
P(u) = P(1+xu) + P(-lu), x = l/(1+l), normalized by [u^m]P = (-1)^(m/2), and checks
the three strict inequalities I > 0, M < 0 and Q > 0 of the paper on the enclosing ball.
All comparisons are made on Arb balls (python-flint) at 1600 bits. The Newton iteration
only proposes a center; the root is isolated by the two strict residual signs at the
center plus and minus 2^-1350 and monotonicity.
"""
import os
import sys
# If python-flint is installed in a separate folder, put its path in ANC_PYLIBS.
if os.environ.get('ANC_PYLIBS'):
    sys.path.insert(0, os.environ['ANC_PYLIBS'])
from flint import arb, arb_poly, ctx
from math import comb

ctx.prec = 1600


def check(m):
    def eq(t):
        return t**m + (t/(1+t))**m - 1
    t = arb(1)
    for _ in range(14):
        t = (t - eq(t)/(m*(t**(m-1) + (t/(1+t))**(m-1)/(1+t)**2))).mid()
    h = arb(2)**(-1350)
    assert eq(t-h) < 0 and eq(t+h) > 0 and 0 < t-h and t+h < 1
    l = t + arb(0, h)
    b = 1 + l
    x = l/b
    X = [x**i for i in range(2*m+1)]
    Y = [(-l)**i for i in range(2*m+1)]
    # kernel coefficients p_j, downward recurrence (1-x^j-y^j) p_j = x^j sum_{i>j} C(i,j) p_i
    a = [arb(0)]*m + [arb((-1)**(m//2))]
    for j in reversed(range(m)):
        a[j] = X[j]*sum(comb(i, j)*a[i] for i in range(j+1, m+1))/(1-X[j]-Y[j])
    I = sum(v/(i+1) for i, v in enumerate(a))          # I = int_0^1 P
    def moments(r):
        # moments T_j of the invariant probability with weights (r, 1-r) on (C, B)
        r0 = [arb(1)]
        for j in range(1, m+1):
            r0.append(r*sum(comb(j, i)*X[i]*r0[i] for i in range(j)) /
                      (1 - r*X[j] - (1-r)*Y[j]))
        return r0
    mu = moments(X[m])
    rho = moments(arb(1)/2)
    # F(u) = int_{C(u)}^b P, D(u) = P'(-lu), as coefficient lists
    F = [sum(a[i]*(b**(i+1)-1)/(i+1) for i in range(m+1))]
    F += [-x*v*(1-Y[i])/(i+1) for i, v in enumerate(a)]
    D = [(i+1)*a[i+1]*Y[i] for i in range(m)]
    G = arb_poly(F)*arb_poly(D)
    Q = m*(X[m-1]-b*Y[m-1])*I/b + b*sum(comb(m+j, m)*G[m+j]*mu[j] for j in range(m+1))/a[m]
    M = sum((i+1)*a[i+1]*(1-Y[i+1])/x*(rho[i]/l - x*rho[i+1]) for i in range(m))
    assert I > 0 and Q > 0 and M < 0, m
    return I, M, Q


if not __debug__:
    raise RuntimeError("assertions must be enabled")
for m in range(2, 256, 2):
    I, M, Q = check(m)
    if m in (2, 4, 254):
        print(m, I.str(10), M.str(10), Q.str(10))
print("PASS: even degrees 2..254, I > 0, M < 0, Q > 0")
