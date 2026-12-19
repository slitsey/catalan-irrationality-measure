"""Numerical checks for Section 10 (not used in the proofs, except part 4).

Self-contained; exact integer arithmetic.  Usage:  py check_chebyshev.py

T = x^2 - 2, G = sum_{n>=0} 1/T^n(x) = sum_k g_k x^{-k}.  D(N, S) is the
determinant of the N x N matrix whose rows are (g_{i+j+1})_{i<N} for
j < N - |S|, followed by (z^i)_{i<N} for z in S in the order -2, 2.
H = D(N, ()), X = D(N, (-2,)), Y = D(N, (2,)), W = D(N, (-2, 2)).

1. The table (10.3) of first values.
2. The formulas of Proposition 10.3 and Corollary 10.2 against direct determinants.
3. Lemma 10.4 (parities), Proposition 10.5 (six coprime pairs) and
   gcd(H_e, H_{e+1}) = 1.
4. The twelve determinants D(e, S) over F_2 for c = 1, 11 <= e <= 13,
   used in Proposition 10.7.
"""
from math import gcd

NMAX = 48


def coefficients(c, K):
    """c_1..c_K of sum_n 1/T^n(x), T = x^2 + c, from 1/T^n(1/u) = u^(2^n)/E_n(u)."""
    tot = [0] * (K + 1)
    E = [1] + [0] * K
    d = 1
    while d <= K:
        L = K - d
        inv = [0] * (L + 1)
        inv[0] = 1
        for k in range(1, L + 1):
            inv[k] = -sum(E[j] * inv[k - j] for j in range(1, k + 1))
        for k in range(L + 1):
            tot[d + k] += inv[k]
        F = [0] * (K + 1)
        for i, a in enumerate(E):
            if a:
                for j, b in enumerate(E):
                    if i + j > K:
                        break
                    F[i + j] += a * b
        if 2 * d <= K:
            F[2 * d] += c
        E = F
        d *= 2
    return tot


def det(M):
    """Exact determinant of an integer matrix (Bareiss)."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def D(cf, N, S):
    rows = [[cf[i + j + 1] for i in range(N)] for j in range(N - len(S))]
    rows += [[z ** i for i in range(N)] for z in S]
    return det(rows)


def main():
    cf = coefficients(-2, 2 * NMAX + 2)
    print('c_1..c_8 =', cf[1:9])
    H = [D(cf, n, ()) for n in range(NMAX + 1)]
    X = [None] + [D(cf, n, (-2,)) for n in range(1, NMAX + 1)]
    Y = [None] + [D(cf, n, (2,)) for n in range(1, NMAX + 1)]
    W = [None, None] + [D(cf, n, (-2, 2)) for n in range(2, NMAX + 1)]
    print('1. H_1..H_4 =', H[1:5], ' X_1..X_4 =', X[1:5], ' Y_1..Y_4 =', Y[1:5], ' W_2..W_4 =', W[2:5])

    bad = []
    for m in range(1, NMAX // 2):
        s = (-1) ** m
        tests = {
            'H_2m': H[2 * m] == s * H[m] ** 2,
            'H_2m+1': H[2 * m + 1] == s * X[m + 1] ** 2,
            'X_2m': 2 * X[2 * m] == s * (X[m] * W[m + 1] + 2 * Y[m] * H[m]),
            'Y_2m': 2 * Y[2 * m] == s * (2 * Y[m] * H[m] - X[m] * W[m + 1]),
            'X_2m+1': 2 * X[2 * m + 1] == s * (X[m + 1] * W[m + 1] + 2 * Y[m + 1] * H[m]),
            'Y_2m+1': 2 * Y[2 * m + 1] == s * (2 * Y[m + 1] * H[m] - X[m + 1] * W[m + 1]),
            'W_2m+1': W[2 * m + 1] == s * W[m + 1] ** 2,
        }
        if m >= 2:
            tests['W_2m'] = W[2 * m] == -4 * s * Y[m] ** 2
        bad += [(m, k) for k, ok in tests.items() if not ok]
    print('2. formulas of Proposition 10.3 and Corollary 10.2, 1 <= m < %d: mismatches %d' % (NMAX // 2, len(bad)))

    odd = all(H[n] % 2 and X[n] % 2 and Y[n] % 2 for n in range(1, NMAX + 1))
    four = all(W[n] % 4 == 0 for n in range(2, NMAX + 1))
    fails = []
    for n in range(1, NMAX):
        pairs = [(H[n], X[n]), (X[n], Y[n]),
                 (H[n], X[n + 1]), (H[n], W[n + 1]), (Y[n], W[n + 1])]
        if n >= 2:
            pairs += [(Y[n], W[n])]
        if any(gcd(a, b) != 1 for a, b in pairs):
            fails.append(n)
    consecutive = [e for e in range(NMAX) if gcd(H[e], H[e + 1]) != 1]
    print('3. H, X, Y odd:', odd, ' 4 | W:', four, ' failures of Proposition 10.5 for n < %d:' % NMAX, fails,
          ' e < %d with gcd(H_e, H_e+1) > 1:' % NMAX, consecutive)

    cf1 = coefficients(1, 30)
    vals = {}
    for e in (11, 12, 13):
        for S in ((), (1,), (0,), (1, 0)):
            vals[(e, S)] = D(cf1, e, S) % 2
    print('4. D(e, S) mod 2 for c = 1, e = 11, 12, 13 and S in {}, {1}, {0}, {1,0}:',
          [vals[(e, S)] for e in (11, 12, 13) for S in ((), (1,), (0,), (1, 0))])


if __name__ == '__main__':
    main()
