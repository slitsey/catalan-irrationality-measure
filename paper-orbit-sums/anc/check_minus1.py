"""Numerical illustration for the case c = -1 (not used in the proofs).  Usage: py check_minus1.py

1. H_e(x^2-1) over Q for e <= 40: (-1)^(e(e-1)/2) H_e is the square of a non-zero rational.
2. The pairs Pi_n = (kappa_{n-1}, kappa_n) (even index first) from Gram-Schmidt agree with
   the moves of Section 9:  {Pi_{2n}, Pi_{2n+1}} = {-A(Pi_n), -B(Pi_n)}, for n < 19.
3. The pairs generated from (1,-1), (-1,1) by A and B to depth 16 have distinct coordinates
   and satisfy Lemma 9.1.
"""
from fractions import Fraction as Fr
from math import isqrt, gcd


def coeffs(c, K):
    tot = [Fr(0)] * (K + 1)
    E = [Fr(1)] + [Fr(0)] * K
    d = 1
    while d <= K:
        L = K - d
        inv = [Fr(0)] * (L + 1)
        inv[0] = Fr(1)
        for k in range(1, L + 1):
            inv[k] = -sum(E[j] * inv[k - j] for j in range(1, k + 1))
        for k in range(L + 1):
            tot[d + k] += inv[k]
        F = [Fr(0)] * (K + 1)
        for i in range(K + 1):
            if E[i]:
                for j in range(K + 1 - i):
                    F[i + j] += E[i] * E[j]
        if 2 * d <= K:
            F[2 * d] += c
        E, d = F, 2 * d
    return tot


def det(M):
    A = [r[:] for r in M]
    n, d = len(A), Fr(1)
    for i in range(n):
        r = next((r for r in range(i, n) if A[r][i] != 0), None)
        if r is None:
            return Fr(0)
        if r != i:
            A[i], A[r] = A[r], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return d


def is_square(q):
    return q > 0 and isqrt(q.numerator) ** 2 == q.numerator and isqrt(q.denominator) ** 2 == q.denominator


cs = coeffs(-1, 200)
ok = all(is_square((-1) ** (e * (e - 1) // 2) * det([[cs[i + j + 1] for j in range(e)] for i in range(e)]))
         for e in range(1, 41))
print('1. (-1)^(e(e-1)/2) H_e is a non-zero square for 1 <= e <= 40:', ok)

# 2. Gram-Schmidt for monic orthogonal polynomials (coefficient lists, low degree first)
L = lambda P: sum(a * cs[k + 1] for k, a in enumerate(P))
mul = lambda P, R: [sum(P[i] * R[k - i] for i in range(len(P)) if 0 <= k - i < len(R)) for k in range(len(P) + len(R) - 1)]
ev = lambda P, z: sum(a * z ** k for k, a in enumerate(P))
Qs, hs = [], []
for j in range(40):
    P = [Fr(0)] * j + [Fr(1)]
    for Q, h in zip(Qs, hs):
        t = L(mul(P, Q)) / h
        P = [a - t * (Q[k] if k < len(Q) else 0) for k, a in enumerate(P)]
    Qs.append(P)
    hs.append(L(mul(P, P)))
kap, s = [], Fr(0)
for Q, h in zip(Qs, hs):
    s += ev(Q, 0) * ev(Q, -1) / h
    kap.append(s)
E = lambda n: (kap[n - 1], kap[n]) if n % 2 else (kap[n], kap[n - 1])
A = lambda p: (1 / (p[1] - p[0]), p[0])
B = lambda p: (1 / (p[1] - p[0]), p[1])
neg = lambda p: (-p[0], -p[1])
ok2 = all({E(2 * n), E(2 * n + 1)} == {neg(A(E(n))), neg(B(E(n)))} for n in range(1, 19))
print('2. {Pi_2n, Pi_2n+1} = {-A(Pi_n), -B(Pi_n)} for 1 <= n < 19:', ok2, ' Pi_1 =', E(1))

# 3. the set of pairs to depth 16
lvl = [(Fr(1), Fr(-1)), (Fr(-1), Fr(1))]
ok3 = True
for depth in range(16):
    for (x, y) in lvl:
        ok3 &= x != y and x != 0 and y != 0
        ok3 &= gcd(x.denominator, y.denominator) == 1 and x.numerator % y.denominator == 0
    lvl = [f(p) for p in lvl for f in (A, B)]
print('3. pairs to depth 16: distinct coordinates and Lemma 9.1 hold:', ok3)
