"""Base tables for the four maps of Theorem 7.2 and the checks of Section 7.

Run:  python base_tables.py   (pure Python 3, exact rational arithmetic only)

For T = x^2 + b x + c the Laurent series G_T = sum_n 1/T^n(x) = sum_k g_k x^{-k}
has integer coefficients, computed from G(x) = 1/x + G(T(x)) by the recurrence
    g_i = [i = 1] + sum_{j >= 1} g_j [u^{i-2j}] (1 + b u + c u^2)^{-j}.
The continued fraction of the truncation sum_{k <= N} g_k x^{-k} is computed by
the Euclidean algorithm on (x^N, sum_k g_k x^{N-k}) over Q.  A convergent of
degree d whose successor has degree d' with d + d' <= N is a convergent of G_T
itself, with error order exactly d + d'.

For each map the script prints, for every degree d < dbar (the bound of Section 7):
  * whether d is a convergent degree (equivalently H_d(G_T) != 0),
  * the gap length l = d' - d,
  * the local data of the convergent at the points of the orbit of 0:
    '-' regular, 's(r)' simple pole with residue r, 'p2' pole of order >= 2.
It checks that every convergent of degree < dbar which is not listed
has l = 1 and is regular at c, and that the last convergent below dbar has a
successor >= dbar.  It also checks the four polynomial pairs (P_0, Q_0) and the
statements used for x^2 - x.
"""
from fractions import Fraction
from math import comb


def coeffs(b, c, N):
    """g_1..g_N of G_T as a list with index 0 unused."""
    out = [0] * (N + 1)
    for i in range(1, N + 1):
        v = 1 if i == 1 else 0
        for j in range(1, i // 2 + 1):
            rest = i - 2 * j
            s = 0
            for k in range(rest // 2 + 1):
                h = rest - 2 * k
                s += (-1) ** (k + h) * comb(j + k + h - 1, k + h) * comb(k + h, k) * b ** h * c ** k
            v += out[j] * s
        out[i] = v
    return out


# polynomials: lists of Fractions, constant term first
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def mul(p, q):
    if not p or not q:
        return []
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)


def scal(p, k):
    return trim([k * a for a in p])


def divmod_poly(a, b):
    a = trim(a)
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and a:
        k = len(a) - len(b)
        f = a[-1] / b[-1]
        q[k] = f
        a = trim([a[i] - (f * b[i - k] if 0 <= i - k < len(b) else 0) for i in range(len(a))])
    return trim(q), a


def ev(p, z):
    v = Fraction(0)
    for a in reversed(p):
        v = v * z + a
    return v


def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))])


def convergents(f, N):
    """List of (d, d_next, p, q): convergents p/q of the series, reliable part only."""
    A = [Fraction(0)] * N + [Fraction(1)]
    B = trim([Fraction(f[N - k]) for k in range(N)])
    s0, s1 = [Fraction(1)], []      # s_i with s_i x^N + t_i B = r_i
    t0, t1 = [], [Fraction(1)]
    r0, r1 = A, B
    out = []
    while r1:
        d = len(t1) - 1
        dn = N - (len(r1) - 1)       # degree of the next denominator
        if d + dn > N:
            break
        p = scal(s1, -1)
        lead = t1[-1]
        out.append((d, dn, scal(p, 1 / lead), scal(t1, 1 / lead)))
        qq, rr = divmod_poly(r0, r1)
        r0, r1 = r1, rr
        s0, s1 = s1, add(s0, scal(mul(qq, s1), -1))
        t0, t1 = t1, add(t0, scal(mul(qq, t1), -1))
    return out


def orbit0(b, c):
    pts, z = [], 0
    while z not in pts:
        pts.append(z)
        z = z * z + b * z + c
    return pts


def local(p, q, z):
    m, qq = 0, q
    lin = [Fraction(-z), Fraction(1)]
    while ev(qq, z) == 0:
        qq, r = divmod_poly(qq, lin)
        assert not r
        m += 1
    if m == 0:
        return '-'
    if m == 1:
        r = ev(p, z) / ev(deriv(q), z)
        return 's(%s)' % r
    return 'p2'


def poly_from_int(v):
    return trim([Fraction(a) for a in v])


def compose_T(P, b, c):
    """P(T(x)) for T = x^2 + b x + c."""
    T = [Fraction(c), Fraction(b), Fraction(1)]
    out, pw = [], [Fraction(1)]
    for a in P:
        out = add(out, scal(pw, a))
        pw = mul(pw, T)
    return out


MAPS = [
    # name, b, c, D, listed convergents (d, l), starting pair (P_0, Q_0), its degree
    ('(x-1)^2', -2, 1, 12, [(1, 1), (2, 2), (5, 2), (8, 1), (10, 4)], ([1], [-1, 1]), 1),
    ('x^2-x-1', -1, -1, 12, [(1, 2), (3, 2), (6, 4)], ([1], [-1, 1]), 1),
    ('(x-1)(x-3)', -4, 3, 48, [(5, 2), (11, 2), (23, 2), (46, 4)],
     ([233, -362, 216, -55, 5], [-4, 257, -448, 256, -60, 5]), 5),
    ('(x-1)(x+2)', 1, -2, 68, [(8, 1), (16, 2), (33, 2), (66, 4)],
     ([-42, -28, 138, 64, -70, -37, 2, 2], [10, -67, -62, 115, 86, -43, -35, 0, 2]), 8),
]


def reduce_frac(p, q):
    """Reduce p/q by the gcd of p and q (over Q), normalise q monic."""
    a, bb = q, p
    while bb:
        _, r = divmod_poly(a, bb)
        a, bb = bb, r
    g = a
    p2, r1 = divmod_poly(p, g)
    q2, r2 = divmod_poly(q, g)
    assert not r1 and not r2
    lead = q2[-1]
    return scal(p2, 1 / lead), scal(q2, 1 / lead)


def main():
    allok = True
    for name, b, c, D, listed, (P0, Q0), d0 in MAPS:
        N = 2 * (D - 1) + 16
        f = coeffs(b, c, N)
        cf = convergents(f, N)
        pts = orbit0(b, c)
        degs = {d: (dn, p, q) for d, dn, p, q in cf}
        print('T = %s  (b, c) = (%d, %d),  degree bound dbar = %d,  N = %d' % (name, b, c, D, N))
        print('  orbit of 0:', pts)
        print("  g_1..g_12 =", f[1:13])
        omitted = [d for d in range(D) if d not in degs]
        print('  degrees < dbar with H_d = 0:', omitted)
        found = []
        for d in range(D):
            if d not in degs:
                continue
            dn, p, q = degs[d]
            data = tuple(local(p, q, z) for z in pts)
            regc = local(p, q, c) == '-'
            if dn - d >= 2 or not regc:
                found.append((d, dn - d))
                print('  listed convergent d = %d, l = %d, L = %d, local data at %s: %s' % (d, dn - d, d + dn, pts, data))
            elif d > 0:
                # unit gap, regular at c
                pass
        ok = found == listed
        print('  listed convergents agree with Table 1:', ok)
        allok &= ok
        last = max(d for d in degs if d < D)
        print('  last convergent below dbar: degree %d, successor %d' % (last, degs[last][0]))
        allok &= degs[last][0] >= D
        # starting pair
        p0, q0 = reduce_frac(poly_from_int(P0), poly_from_int(Q0))
        dn, p, q = degs[d0]
        ok2 = (p0, q0) == (p, q) and len(q0) - 1 == d0
        print('  P_0/Q_0 is the convergent of degree %d: %s' % (d0, ok2))
        allok &= ok2
        # lifts of the starting pair: P_{k+1} = Q_k(T) + x P_k(T), Q_{k+1} = x Q_k(T)
        Pk, Qk = poly_from_int(P0), poly_from_int(Q0)
        for k in range(1, 3):
            Pk, Qk = add(compose_T(Qk, b, c), mul([Fraction(0), Fraction(1)], compose_T(Pk, b, c))), \
                mul([Fraction(0), Fraction(1)], compose_T(Qk, b, c))
            pr, qr = reduce_frac(Pk, Qk)
            dk = len(qr) - 1
            okk = dk in degs and degs[dk][1:] == (pr, qr)
            print('  lift %d of the starting pair: reduced degree %d, equals that convergent: %s' % (k, dk, okk))
            allok &= okk
        print()
    # x^2 - x : 1/(x-1) has error order 4
    f = coeffs(-1, 0, 8)
    print("T = x^2-x: g_1..g_8 =", f[1:])
    ok3 = f[1:5] == [1, 1, 1, 2]
    print('  1/(x-1) = x^-1 + x^-2 + x^-3 + x^-4 + ...; G_T - 1/(x-1) has order 4:', ok3)
    allok &= ok3
    print()
    print('PASS' if allok else 'FAIL')


if __name__ == '__main__':
    main()
