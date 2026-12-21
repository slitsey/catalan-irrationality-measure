"""Numerical values of q_1 and delta_1 (Theorem 6, Remark 5.7 of the paper).

Floating-point computation in 512-bit arithmetic (python-flint, midpoints of
Arb balls; no error bounds are certified).  The values are numerical, not
enclosures, and no proof in the paper uses them.

Method.
1. For each order d the doubling fixed point is computed in the signed-root
   form of Section 2.2 of the paper:
       E(E(q x)^d) = -lambda E(x),  E(0) = 1,  q = lambda^d,  0 <= x <= 1,
   with E a Chebyshev series of degree N on [0, 1], collocated at the N + 1
   Chebyshev points of the first kind, and solved by Newton's method in the
   N + 1 coefficients and lambda.  The degree N is raised until the last ten
   coefficients are below 1e-40; at each order used, the solve is repeated
   with degree 1.25 N + 4 and the changes in q_d and delta(d) are printed.
   The solution is continued in d from the
   quadratic fixed point at d = 2 (checked against Feigenbaum's constants).
2. The marked eigenvalue delta(d) is the dominant eigenvalue of the operator
       (T v)(x) = v(q x)/q + v(G(x))/G'(x),   G(x) = E(q x)^d,
   of Lemma 2.2, collocated on Chebyshev polynomials of degree M on [0, 1],
   computed by power iteration from v = 1 (the cone eigenvector of
   Proposition 5.3 is positive).  Two values of M are
   compared.
3. Theorem 7 (expansion to all orders) gives q_d = q + q_1/d + q_2/d^2 + ...
   and delta(d) = delta_inf + delta_1/d + ..., with Gevrey-one remainders.
   The values at the orders d = 400/j (j = 4, ..., 16) are interpolated by
   polynomials in nu = 1/d through the K + 1 points nearest nu = 0, and the
   interpolant is evaluated at nu = 0 (value) and differentiated there
   (first coefficient), for K = 6, ..., 12.  The spread over K is printed.
   Orders above 100 are not used: there the continuation needs degrees
   N > 300, at which this collocation becomes too ill-conditioned for the
   simple solver used here to be trusted.

Run:  python -I first_order_values.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
import time
from flint import arb, arb_mat, ctx

ctx.prec = 512
TAIL = 1e-40


def basis(pts, N, deriv=False):
    """Rows T_k(2x-1), k = 0..N, at the points (and their x-derivatives)."""
    T, D = [], []
    for x in pts:
        s = 2 * x - 1
        t = [arb(1), s]
        u = [arb(1), 2 * s]
        for k in range(2, N + 1):
            t.append(2 * s * t[-1] - t[-2])
            u.append(2 * s * u[-1] - u[-2])
        T.append(t[:N + 1])
        if deriv:
            D.append([arb(0)] + [2 * k * u[k - 1] for k in range(1, N + 1)])
    return (T, D) if deriv else T


def dot(row, c):
    s = arb(0)
    for a, b in zip(row, c):
        s += a * b
    return s


def nodes(N):
    pi = arb.pi()
    return [(1 + ((k + arb(1) / 2) * pi / (N + 1)).cos()) / 2 for k in range(N + 1)]


def newton(d, c, lam, N, iters=14):
    """Newton's method; returns (c, lam, converged)."""
    d = arb(d)
    c = (list(c) + [arb(0)] * (N + 1))[:N + 1]
    xs = nodes(N)
    T0 = basis([arb(0)], N)[0]
    Tx = basis(xs, N)
    prev = None
    for it in range(iters):
        q = lam ** d
        Tqx, Dqx = basis([q * x for x in xs], N, deriv=True)
        Eqx = [dot(r, c) for r in Tqx]
        if any(not (e > 0) for e in Eqx):
            return c, lam, False
        dEqx = [dot(r, c) for r in Dqx]
        Ex = [dot(r, c) for r in Tx]
        G = [e ** d for e in Eqx]
        TG, DG = basis(G, N, deriv=True)
        EG = [dot(r, c) for r in TG]
        dEG = [dot(r, c) for r in DG]
        R = [EG[i] + lam * Ex[i] for i in range(N + 1)] + [dot(T0, c) - 1]
        A = arb_mat(N + 2, N + 2)
        for i in range(N + 1):
            f = dEG[i] * d * Eqx[i] ** (d - 1)
            for k in range(N + 1):
                A[i, k] = (TG[i][k] + f * Tqx[i][k] + lam * Tx[i][k]).mid()
            A[i, N + 1] = (f * dEqx[i] * xs[i] * d * lam ** (d - 1) + Ex[i]).mid()
        for k in range(N + 1):
            A[N + 1, k] = T0[k]
        rhs = arb_mat(N + 2, 1, [-(r.mid()) for r in R])
        st = A.solve(rhs, nonstop=True, algorithm="approx")
        sz = max(abs(float(st[k, 0].mid())) for k in range(N + 2))
        if prev is not None and prev < 1e-30 and not (sz < prev):
            # the steps stopped decreasing at the working precision:
            # keep the current iterate (the increasing step is not applied)
            return c, lam, True
        if sz != sz or sz > 0.2:
            return c, lam, False
        c = [(c[k] + st[k, 0]).mid() for k in range(N + 1)]
        lam = (lam + st[N + 1, 0]).mid()
        if sz < 1e-80:
            return c, lam, True
        prev = sz
    return c, lam, sz < 1e-40


def delta(d, c, lam, N, M, iters=60):
    d = arb(d)
    q = lam ** d
    xs = nodes(M)
    Tq, Dq = basis([q * x for x in xs], N, deriv=True)
    Eqx = [dot(r, c) for r in Tq]
    dEqx = [dot(r, c) for r in Dq]
    G = [e ** d for e in Eqx]
    dG = [d * Eqx[i] ** (d - 1) * dEqx[i] * q for i in range(M + 1)]
    B = arb_mat([[v.mid() for v in row] for row in basis(xs, M)])
    TqM = basis([q * x for x in xs], M)
    TGM = basis(G, M)
    A = arb_mat(M + 1, M + 1)
    for i in range(M + 1):
        for k in range(M + 1):
            A[i, k] = (TqM[i][k] / q + TGM[i][k] / dG[i]).mid()
    Mop = B.solve(A, nonstop=True, algorithm="approx")
    T0 = basis([arb(0)], M)[0]
    v = arb_mat(M + 1, 1, [arb(1)] + [arb(0)] * M)
    ev = arb(0)
    for it in range(iters):
        w = Mop * v
        ev = sum((T0[k] * w[k, 0] for k in range(M + 1)), arb(0)).mid()
        v = arb_mat(M + 1, 1, [(w[k, 0] / ev).mid() for k in range(M + 1)])
    return ev


def tail(c):
    return max(abs(float(x)) for x in c[-10:])


def s(x, n=40):
    return x.mid().str(n, radius=False)


def main():
    t_start = time.time()
    # quadratic fixed point from a crude start
    N = 40
    c = [arb(1) - arb("1.5276") / 2 + arb("0.1048") * 3 / 8,
         -arb("1.5276") / 2 + arb("0.1048") / 2, arb("0.1048") / 8]
    lam = arb("0.3995")
    c, lam, ok = newton(2, c, lam, N)
    assert ok
    alpha2 = -1 / lam
    delta2 = delta(2, c, lam, N, 40)
    print("d = 2: alpha =", s(alpha2, 30), " delta =", s(delta2, 30))
    assert abs(alpha2 - arb("-2.502907875095892822283902873218")) < arb("1e-25")
    assert abs(delta2 - arb("4.669201609102990671853203820466")) < arb("1e-25")

    targets = [arb(400) / j for j in range(16, 3, -1)]
    tvals = [float(t) for t in targets]
    d_prev, c_prev, l_prev = None, None, None
    d_cur = 2.0
    ratio = 1.1
    data = []
    ti = 0
    while ti < len(targets):
        goal = tvals[ti]
        d_new = min(d_cur * ratio, goal)
        hit = abs(d_new - goal) < 1e-12
        dn = targets[ti] if hit else arb(d_new)
        # secant predictor in d
        if c_prev is not None:
            r = (d_new - d_cur) / (d_cur - d_prev)
            L = max(len(c), len(c_prev))
            a1 = c + [arb(0)] * (L - len(c))
            a0 = c_prev + [arb(0)] * (L - len(c_prev))
            cp = [(a1[k] + r * (a1[k] - a0[k])).mid() for k in range(L)]
            lp = (lam + r * (lam - l_prev)).mid()
        else:
            cp, lp = c, lam
        cn, ln, ok = newton(dn, cp, lp, N)
        if not ok:
            ratio = 1 + (ratio - 1) / 2
            assert ratio > 1.001, "continuation failed at d = %g" % d_new
            continue
        while tail(cn) > TAIL:
            N = int(N * 1.2) + 4
            cn, ln, ok = newton(dn, cn, ln, N)
            assert ok
        d_prev, c_prev, l_prev = d_cur, c, lam
        d_cur, c, lam = d_new, cn, ln
        ratio = min(1.1, ratio * 1.5)
        if hit:
            q = lam ** dn
            e1 = delta(dn, c, lam, N, 100)
            e2 = delta(dn, c, lam, N, 130)
            # check of the degree: solve again with a larger N
            N2 = int(N * 1.25) + 4
            c2, l2, ok2 = newton(dn, c, lam, N2)
            assert ok2
            dq = abs(l2 ** dn - q)
            de = abs(delta(dn, c2, l2, N2, 100) - e1)
            data.append((dn, q, e1))
            print("d = %8.3f  N = %3d  q_d = %s  delta(d) = %s" % (float(dn), N, s(q, 42), s(e1, 38)))
            print("    changes: M 100 -> 130: %.1e;  N %d -> %d: q %.1e, delta %.1e  (%.0f s)"
                  % (float(abs(e1 - e2)), N, N2, float(dq), float(de), time.time() - t_start), flush=True)
            ti += 1

    # extrapolation in nu = 1/d
    data.sort(key=lambda t: -float(t[0]))     # largest d first, i.e. smallest nu
    nus = [1 / t[0] for t in data]

    def extrap(vals, K):
        """value and first derivative at nu = 0 of the interpolant through K+1 points"""
        xs, ys = nus[:K + 1], vals[:K + 1]
        v0, v1 = arb(0), arb(0)
        for i in range(K + 1):
            # Lagrange basis l_i(0) and l_i'(0)
            num = arb(1)
            den = arb(1)
            for j in range(K + 1):
                if j != i:
                    num *= (0 - xs[j])
                    den *= (xs[i] - xs[j])
            li0 = num / den
            dli = arb(0)
            for m in range(K + 1):
                if m == i:
                    continue
                p = arb(1)
                for j in range(K + 1):
                    if j != i and j != m:
                        p *= (0 - xs[j])
                dli += p
            dli = dli / den
            v0 += ys[i] * li0
            v1 += ys[i] * dli
        return v0.mid(), v1.mid()

    print()
    print(" K   q_inf                      q_1                   delta_inf               delta_1")
    res = []
    for K in range(6, 13):
        q0, q1 = extrap([t[1] for t in data], K)
        e0, e1 = extrap([t[2] for t in data], K)
        res.append((q0, q1, e0, e1))
        print("%2d  %s  %s  %s  %s" % (K, s(q0, 20), s(q1, 16), s(e0, 18), s(e1, 15)))
    print()
    print("total time %.0f s" % (time.time() - t_start))


if __name__ == "__main__":
    main()
