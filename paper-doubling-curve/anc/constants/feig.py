"""Feigenbaum fixed point and linearized doubling spectrum. ONE solver, parametrised by N, precision and the critical order d (default 2).
g(x)=G(|x|^d), G(z)=sum_{k<N} a_k z^k, z=|x|^d, G(z)=alpha*G(Q(z)), Q=G(w)^d, w=z/s, s=|alpha|^d, alpha=1/g(1).
L z^k = alpha*[P(z) w^k + Q^k],  P=d G(w)^(d-1) G'(Q)   (fixed-alpha linearisation).  d=2: s=alpha^2, Q=G(w)^2, P=2 G(w) G'(Q).
Run: PYTHONPATH=<plea>/work/pylibs py feig.py
"""
import sys, time, json, os, pickle
import flint
from flint import arb, arb_poly, arb_mat, acb, acb_mat, ctx

HERE = os.path.dirname(os.path.abspath(__file__))

def trunc(p, N): return p.truncate(N)
def compose(coef, Q, N):
    """sum coef[k] Q^k mod z^N (Horner)."""
    r = arb_poly([coef[-1]])
    for c in reversed(coef[:-1]):
        r = (r * Q).truncate(N) + c
    return r
def powser(p, e, N):
    """p^e mod z^N for a series p with p(0)=1, e a real arb: exact repeated squaring if e is a nonnegative integer,
    else the recurrence n q_n = sum_{k=1}^n (e k - (n-k)) p_k q_{n-k}."""
    if e == e.floor() and e >= 0:
        n = int(float(e)); r = arb_poly([1]); b = p
        while n:
            if n & 1: r = (r * b).truncate(N)
            n >>= 1
            if n: b = (b * b).truncate(N)
        return r
    pc = list(p.coeffs()); pc += [arb(0)] * (N - len(pc))
    q = [arb(1)]
    for n in range(1, N):
        q.append(sum(((e * k - (n - k)) * pc[k] * q[n - k] for k in range(1, n + 1)), arb(0)) / n)
    return arb_poly(q)
def spow(alpha, d):
    """s = |alpha|^d; d = 2 gives alpha*alpha."""
    return alpha * alpha if d == 2 else abs(alpha) ** d
def pad(p, N):
    c = list(p.coeffs()); c += [arb(0)] * (N - len(c)); return c[:N]

def parts(a, alpha, N, d=2):
    d = arb(d)
    a2 = spow(alpha, d)
    Gw = arb_poly([a[k] / a2 ** k for k in range(N)])
    Q = powser(Gw, d, N)
    Gp = arb_poly([k * a[k] for k in range(1, N)])
    GQ = compose(a, Q, N)
    GpQ = compose([k * a[k] for k in range(1, N)], Q, N)
    return Gw, Q, GQ, GpQ

def residual(a, alpha, N, d=2):
    Gw, Q, GQ, GpQ = parts(a, alpha, N, d)
    GQc = pad(GQ, N)
    return [a[k] - alpha * GQc[k] for k in range(N)]

def Lmatrix(a, alpha, N, parts_=None, d=2):
    d = arb(d)
    Gw, Q, GQ, GpQ = parts_ or parts(a, alpha, N, d)
    P = (d * powser(Gw, d - 1, N) * GpQ).truncate(N)
    Pc = pad(P, N)
    a2 = spow(alpha, d)
    M = arb_mat(N, N)
    Qk = arb_poly([1])
    for k in range(N):
        qc = pad(Qk, N)
        s = a2 ** (-k)
        for r in range(N):
            v = qc[r]
            if r >= k: v = v + Pc[r - k] * s
            M[r, k] = alpha * v
        Qk = (Qk * Q).truncate(N)
    return M

def newton_step(a, alpha, N, d=2):
    d = arb(d)
    Gw, Q, GQ, GpQ = parts(a, alpha, N, d)
    GQc = pad(GQ, N)
    F = [a[k] - alpha * GQc[k] for k in range(N)]
    L = Lmatrix(a, alpha, N, (Gw, Q, GQ, GpQ), d)
    # d/dalpha of alpha*G(Q): GQ + alpha*G'(Q)*dQ/dalpha, dQ = 2 Gw dGw, dGw = sum a_k(-2k)alpha^{-2k-1} z^k
    s = spow(alpha, d)
    # alpha*|alpha|^(dk): for even integer d this is alpha^(dk+1) exactly (keeps d=2 bit-identical), otherwise alpha*s^k
    sgnpow = (lambda k: alpha ** (int(float(d)) * k + 1)) if (d == d.floor() and int(float(d)) % 2 == 0) else (lambda k: alpha * s ** k)
    dGw = arb_poly([a[k] * (-d * k) / sgnpow(k) for k in range(N)])
    dQ = (d * powser(Gw, d - 1, N) * dGw).truncate(N)
    dA = pad(GQ + (alpha * GpQ * dQ).truncate(N), N)
    J = arb_mat(N, N)   # unknowns: a_1..a_{N-1}, alpha  -> columns 0..N-2, N-1
    for r in range(N):
        for j in range(1, N):
            J[r, j - 1] = (1 if r == j else 0) - L[r, j]
        J[r, N - 1] = -dA[r]
    rhs = arb_mat(N, 1, [-f for f in F])
    d = J.solve(rhs, algorithm='approx')
    a2 = [a[0]] + [(a[j] + d[j - 1, 0]).mid() for j in range(1, N)]
    al = (alpha + d[N - 1, 0]).mid()
    nrm = max(abs(f).mid() for f in F)
    return a2, al, nrm

def solve_fixed(a, alpha, N, bits, tol_digits, maxit=12, log=print, d=2):
    ctx.prec = bits
    a = [arb(x).mid() for x in a] + [arb(0)] * (N - len(a))
    alpha = arb(alpha).mid()
    for it in range(maxit):
        t = time.time()
        a, alpha, nrm = newton_step(a, alpha, N, d)
        log(f'  newton N={N} bits={bits} it={it} |F|(before)=1e{float(nrm.log()/arb(10).log()) if nrm > 0 else -999:.1f} [{time.time()-t:.1f}s]')
        if nrm > 0 and nrm < arb(10) ** (-tol_digits): break
    return a, alpha

def eig_refine(M, lam, N, bits, iters=40, tol_digits=None, seed=None, log=print):
    """Rayleigh-quotient style inverse iteration starting at lam (arb); returns lam, vector."""
    ctx.prec = bits
    v = seed if seed is not None else arb_mat(N, 1, [arb(1) / (1 + k) for k in range(N)])
    i0 = 0
    lam = arb(lam).mid()
    I = arb_mat(N, N)
    for k in range(N): I[k, k] = 1
    prev = None
    for it in range(iters):
        A = M - lam * I
        y = A.solve(v, algorithm='approx')
        # normalise by largest component of y
        mx = max(range(N), key=lambda i: abs(y[i, 0].mid()))
        i0 = mx
        # eigenvalue estimate lam + v[i0]/y[i0]
        new = lam + v[i0, 0] / y[i0, 0]
        v = y * (arb(1) / y[i0, 0])
        v = arb_mat(N, 1, [x.mid() for x in v.entries()])
        d = abs(new - lam).mid()
        lam = new.mid()
        log(f'    eig it={it} step=1e{float(d.log()/arb(10).log()) if d > 0 else -999:.1f}')
        if d == 0 or (tol_digits and d < arb(10) ** (-tol_digits)): break
    return lam, v
