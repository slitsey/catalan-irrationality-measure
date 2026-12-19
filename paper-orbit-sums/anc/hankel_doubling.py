"""Numerical checks of the doubling identity over finite fields (not used in the proofs).

Self-contained; exact arithmetic in F_p only.  Usage:  py hankel_doubling.py

Notation as in the paper.  T = x^2 + c over F_p, G = sum_{n>=0} 1/T^n(x),
L(x^k) = g_{k+1}.  Z = (z_0, z_1, ...) is the forward orbit of z_0 = c in order
of first appearance.  For S a set of indices into Z with |S| <= N,
D(N, S) is the determinant of the N x N matrix whose rows are
(g_{i+j+1})_{i<N} for j < N - |S|, followed by (z^i)_{i<N} for z in S
in increasing index order.  D(N, ()) = H_N.

The doubling identity (Proposition 10.1 of the paper) is implemented by
`terms`, with the sign given by formula (10.2) of Proposition 10.1.
The starting vectors are computed by direct determinants; the closure uses only `terms`.
"""
from itertools import combinations, product


class Fp:
    def __init__(self, p, c):
        self.p, self.c = p, c % p
        Z, idx = [self.c], {self.c: 0}
        i = 0
        while i < len(Z):
            v = (Z[i] * Z[i] + self.c) % p
            if v not in idx:
                idx[v] = len(Z)
                Z.append(v)
            i += 1
        self.Z, self.idx = Z, idx
        self.Tidx = [idx[(z * z + self.c) % p] for z in Z]
        self.subsets = [S for r in range(len(Z) + 1) for S in combinations(range(len(Z)), r)]

    # ---------- the series and direct determinants
    def coeffs(self, K):
        """c_1..c_K of g (list indexed 0..K, entry 0 unused)."""
        p, c = self.p, self.c
        tot = [0] * (K + 1)
        E = [1] + [0] * K           # E_n(u) with 1/T^n(1/u) = u^(2^n)/E_n(u)
        d = 1
        while d <= K:
            L = K - d
            inv = [0] * (L + 1)
            inv[0] = 1
            for k in range(1, L + 1):
                inv[k] = -sum(E[j] * inv[k - j] for j in range(1, k + 1)) % p
            for k in range(L + 1):
                tot[d + k] = (tot[d + k] + inv[k]) % p
            F = [0] * (K + 1)
            for i in range(K + 1):
                if E[i]:
                    for j in range(K + 1 - i):
                        F[i + j] = (F[i + j] + E[i] * E[j]) % p
            if 2 * d <= K:
                F[2 * d] = (F[2 * d] + c) % p
            E, d = F, 2 * d
        return tot

    def det(self, M):
        p = self.p
        A = [[x % p for x in r] for r in M]
        n, d = len(A), 1
        for i in range(n):
            r = next((r for r in range(i, n) if A[r][i]), None)
            if r is None:
                return 0
            if r != i:
                A[i], A[r] = A[r], A[i]
                d = -d
            d = d * A[i][i] % p
            iv = pow(A[i][i], -1, p)
            for r in range(i + 1, n):
                if A[r][i]:
                    f = A[r][i] * iv % p
                    A[r] = [(A[r][k] - f * A[i][k]) % p for k in range(n)]
        return d % p

    def D_direct(self, N, S, cs):
        a = N - len(S)
        rows = [[cs[i + j + 1] for i in range(N)] for j in range(a)]
        rows += [[pow(self.Z[s], i, self.p) if i else 1 for i in range(N)] for s in S]
        return self.det(rows) if N else 1

    # ---------- the doubling identity with the closed-form sign
    def terms(self, m, eps, S):
        """D(2m+eps, S) = sum coef * D(m+eps, SU) * D(m+tU, SV); requires 2m+eps-|S| >= 1."""
        p = self.p
        s = len(S)
        a = 2 * m + eps - s
        assert a >= 1
        P, Q = a // 2, (a + 1) // 2
        need = eps + (s - eps + 1) // 2          # number of U among (ell_0, points)
        out = []
        for t0, *tz in product((0, 1), repeat=1 + s):   # 1 = U, 0 = V
            if t0 + sum(tz) != need:
                continue
            u = sum(tz)
            weight = 1
            dead = False
            for z, t in zip(S, tz):
                if t == 0:
                    zv = self.Z[z]
                    if zv == 0:
                        dead = True
                        break
                    weight = weight * (pow(zv, -1, p) if t0 else zv) % p
            if dead:
                continue
            Ul = ([0] if t0 else []) + [self.Tidx[z] for z, t in zip(S, tz) if t]
            Vl = ([0] if t0 else []) + [self.Tidx[z] for z, t in zip(S, tz) if not t]
            if len(set(Ul)) < len(Ul) or len(set(Vl)) < len(Vl):
                continue
            inv = lambda L: sum(1 for i in range(len(L)) for j in range(i + 1, len(L)) if L[i] > L[j])
            invS = sum(1 for i in range(s) for j in range(i + 1, s) if tz[i] == 0 and tz[j] == 1)
            f = (m * (m - 1) // 2 + eps * m + (Q - 1) * P - Q * (Q - 1) // 2 + (Q - 1) * u
                 + (0 if t0 else P + u) + ((P + Q - 1) if t0 else 0)
                 + invS + inv(Ul) + inv(Vl))
            coef = (-1) ** f * weight % p
            out.append((coef, (m + eps, tuple(sorted(Ul))), (m + t0, tuple(sorted(Vl)))))
        return out

    def D_rec(self, N, S, cs, memo, base=3):
        if (N, S) in memo:
            return memo[(N, S)]
        if N <= base or N - len(S) < 1:
            v = self.D_direct(N, S, cs)
        else:
            m, eps = divmod(N, 2)
            v = sum(co * self.D_rec(*A, cs, memo) * self.D_rec(*B, cs, memo)
                    for co, A, B in self.terms(m, eps, S)) % self.p
        memo[(N, S)] = v
        return v

    # ---------- the window maps and their closure
    def window(self, m, cs):
        return tuple(self.D_direct(m + i, S, cs) for i in range(3) for S in self.subsets)

    def step(self, par, v, b):
        """window at 2m+b from (m mod 2, window at m); valid for m >= 2."""
        ns, sidx = len(self.subsets), {S: k for k, S in enumerate(self.subsets)}
        mrep = 2 + par                          # any m >= 2 of the right parity (the sign has period two in m)
        new = []
        for i in range(3):
            sh, eps = divmod(b + i, 2)
            for S in self.subsets:
                val = 0
                for co, (n1, s1), (n2, s2) in self.terms(mrep + sh, eps, S):
                    val += co * v[(n1 - mrep) * ns + sidx[s1]] * v[(n2 - mrep) * ns + sidx[s2]]
                new.append(val % self.p)
        return tuple(new)

    def closure(self, cs):
        starts = [(0, self.window(2, cs)), (1, self.window(3, cs))]
        seen, stack = set(starts), list(starts)
        while stack:
            par, v = stack.pop()
            for b in (0, 1):
                key = (b, self.step(par, v, b))
                if key not in seen:
                    seen.add(key)
                    stack.append(key)
        return starts, seen

    def pattern(self, v):
        ns = len(self.subsets)
        return ''.join('0' if v[i * ns] == 0 else '*' for i in range(3))


def explicit_double(par, k, u, u1):
    """Proposition 10.3 of the paper reduced modulo 3: (H,X,Y,W) at 2m+k from (H,X,Y,W) at m and m+1.
    par = m mod 2, k in {0,1}.  Entries are integers mod 3."""
    s = 1 if par == 0 else -1
    H, X, Y, W = u
    H1, X1, Y1, W1 = u1
    if k == 0:
        out = (s * H * H, s * (H * Y - X * W1), s * (H * Y + X * W1), -s * Y * Y)
    else:
        out = (s * X1 * X1, s * (H * Y1 - X1 * W1), s * (H * Y1 + X1 * W1), s * W1 * W1)
    return tuple(x % 3 for x in out)


def explicit_closure(v2, v3):
    """The two doubling maps (m -> 2m and m -> 2m+1) on F_2 x F_3^12, a finite-state check modulo 3 that the paper does not use; vectors as (H,X,Y,W) at m, m+1, m+2."""
    def Psi(b, par, v):
        u = [v[4 * i:4 * i + 4] for i in range(3)]
        new = ()
        for i in range(3):
            kk, eps = divmod(b + i, 2)          # index 2(m+kk)+eps
            new += explicit_double((par + kk) % 2, eps, u[kk], u[kk + 1])
        return (b, new)
    starts = [(0, v2), (1, v3)]
    seen, stack = set(starts), list(starts)
    while stack:
        par, v = stack.pop()
        for b in (0, 1):
            key = Psi(b, par, v)
            if key not in seen:
                seen.add(key)
                stack.append(key)
    return seen


def fmt_formulas(A):
    """D(2m+eps,S) in terms of D(m,.), D(m+1,.), for m even and m odd."""
    name = lambda S: '{' + ','.join(str(A.Z[s]) for s in S) + '}'
    lines = []
    for eps in (0, 1):
        for S in A.subsets:
            for par in (0, 1):
                m = 4 + par
                ts = A.terms(m, eps, S)
                body = ' '.join('%+d D(m%s,%s) D(m%s,%s)' % (
                    (co if co <= A.p // 2 else co - A.p),
                    '' if n1 == m else '+%d' % (n1 - m), name(s1),
                    '' if n2 == m else '+%d' % (n2 - m), name(s2)) for co, (n1, s1), (n2, s2) in ts)
                lines.append('D(2m+%d,%s), m %s: %s' % (eps, name(S), 'even' if par == 0 else 'odd', body or '0'))
    return lines


def main():
    out = []
    pr = lambda *x: (print(*x), out.append(' '.join(str(y) for y in x)))

    # 1. sanity: doubling identity against direct determinants (a numerical check)
    for p, c, Nmax in ((3, 1, 40), (2, 1, 40), (5, 1, 30), (7, 2, 30), (5, 4, 30)):
        A = Fp(p, c)
        cs = A.coeffs(2 * Nmax + 2)
        bad = 0
        for N in range(4, Nmax + 1):
            m, eps = divmod(N, 2)
            for S in A.subsets:
                if len(S) > 3 or N - len(S) < 1:
                    continue
                lhs = A.D_direct(N, S, cs)
                rhs = sum(co * A.D_direct(*X, cs) * A.D_direct(*Y, cs) for co, X, Y in A.terms(m, eps, S)) % p
                bad += lhs != rhs
        pr('check of the doubling identity, p=%d c=%d, 4<=N<=%d: mismatches %d' % (p, c, Nmax, bad))

    # 2. the case F_3, c = 1
    A = Fp(3, 1)
    cs = A.coeffs(400)
    pr('F_3, c=1: Z =', A.Z, ' subsets S (as points):', [[A.Z[s] for s in S] for S in A.subsets])
    pr('c_1..c_12 mod 3:', cs[1:13])
    pr('H_0..H_3 mod 3:', [A.D_direct(e, (), cs) for e in range(4)])
    starts, C = A.closure(cs)
    for par, v in starts:
        pr('start m=%d: ' % (2 + par), [v[i * 4:(i + 1) * 4] for i in range(3)])
    pats = {}
    for par, v in C:
        pats[A.pattern(v)] = pats.get(A.pattern(v), 0) + 1
    pr('closed set size:', len(C), ' distinct vectors:', len({v for _, v in C}))
    pr('zero patterns of (H_m, H_m+1, H_m+2) (0 = zero, * = nonzero):', dict(sorted(pats.items())))
    pr('two adjacent zeros occur:', any('00' in k for k in pats))
    # the same closure with the formulas of Proposition 10.3 reduced modulo 3
    CE = explicit_closure(starts[0][1], starts[1][1])
    pr('closure with the formulas of Proposition 10.3 reduced modulo 3: size', len(CE), ' equal to the closure above:', CE == C)
    # Proposition 10.3 modulo 3 against direct determinants (a numerical check)
    okE = all(explicit_double(m % 2, k, [A.D_direct(m, S, cs) for S in A.subsets],
                              [A.D_direct(m + 1, S, cs) for S in A.subsets])
              == tuple(A.D_direct(2 * m + k, S, cs) for S in A.subsets)
              for m in range(2, 40) for k in (0, 1))
    pr('Proposition 10.3 modulo 3 equals direct determinants for 2<=m<40:', okE)
    for line in fmt_formulas(A):
        pr(line)
    # path check (a numerical check): window along binary digits equals recursion values
    memo = {}
    ok = True
    for m in range(2, 300):
        bits = bin(m)[2:]
        k = int(bits[:2], 2)
        par, v = k % 2, A.window(k, cs)
        for bt in bits[2:]:
            v = A.step(par, v, int(bt))
            par = int(bt)
        true = tuple(A.D_rec(m + i, S, cs, memo) for i in range(3) for S in A.subsets)
        ok &= v == true
    pr('path windows equal recursion windows for 2<=m<300:', ok)
    zs = [e for e in range(1, 160) if A.D_direct(e, (), cs) == 0]
    pr('direct zeros of H_e mod 3, e<160:', zs)

    # 3. the case F_2, c = 1 (= c = -1)
    B = Fp(2, 1)
    cs2 = B.coeffs(200)
    pr('F_2, c=1: Z =', B.Z)
    _, C2 = B.closure(cs2)
    pats2 = {}
    for par, v in C2:
        pats2[B.pattern(v)] = pats2.get(B.pattern(v), 0) + 1
    pr('F_2 closed set size:', len(C2), ' patterns:', dict(sorted(pats2.items())))
    pr('F_2: D(e,S) for e=11,12,13 and all S:', [[B.D_direct(e, S, cs2) for S in B.subsets] for e in (11, 12, 13)])
    zs2 = [e for e in range(1, 100) if B.D_direct(e, (), cs2) == 0]
    pr('F_2: zeros of H_e, e<100:', zs2)

    with open('hankel_doubling_output.txt', 'w') as fh:
        fh.write('\n'.join(out) + '\n')


if __name__ == '__main__':
    main()
