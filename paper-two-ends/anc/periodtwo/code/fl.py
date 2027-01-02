"""Float64 implementation of the A1 section 03 shape system F and spectral system G
at one parameter point, in spatial Taylor coefficients.  Proposal generation only:
nothing computed here is used as evidence.

Unknowns X = [V(n), E(n), h(n), B(n), K(n), beta, d, rho]; V,E live on the positive
disk w = C + r xi, h,B,K on the negative disk y = 1 - (c + R xi)^2.  K is stored in the
root coordinate xi = (sqrt(1-x) - c)/R.  Spectral unknowns Z = [v,e,H,b,j, bdot, rdot, ell].
"""
import numpy as np
from pathlib import Path
HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data'
S2 = np.sqrt(2.0)


def load_rows(name):
    return [np.array([float(t) for t in line.split()]) for line in (DATA / name).read_text().split('\n') if line.strip()]


FRAME = load_rows('moving-frame.txt')      # c, C, logR, logr
ACOEF = load_rows('trial-512-68.txt')[0]
pv = np.polynomial.polynomial.polyval


def frame(z):
    c, C, lR, lr = FRAME
    return pv(z, ACOEF), pv(z, C), np.exp(pv(z, lr)), pv(z, c), np.exp(pv(z, lR))


def fcoef(vals, n):
    """first n Taylor coefficients from M samples on the unit circle (axis 0)."""
    M = vals.shape[0]
    return np.fft.fft(vals, axis=0)[:n] / M


def fvals(coef, M):
    pad = np.zeros((M,) + coef.shape[1:], complex)
    pad[:len(coef)] = coef
    return np.fft.ifft(pad, axis=0) * M


def hv(coef, u):
    return pv(u, coef)


def dcoef(coef):
    return coef[1:] * np.arange(1, len(coef))


def quot(coef, m):
    """synthetic division: coefficients of (k(x)-k(m))/(x-m)."""
    n = len(coef)
    q = np.zeros(n - 1, complex)
    acc = 0
    for i in range(n - 1, 0, -1):
        acc = coef[i] + m * acc
        q[i - 1] = acc
    return q


class Node:
    def __init__(self, z, n, M=None):
        self.z = z
        self.n = n
        self.M = M or 4 * n
        self.a, self.C, self.r, self.c, self.R = frame(z)
        M = self.M
        self.xi = np.exp(2j * np.pi * np.arange(M) / M)
        self.w = self.C + self.r * self.xi
        self.y = 1 - (self.c + self.R * self.xi) ** 2
        self.q = self.a ** 2

    def rootc(self, x):
        s = np.sqrt(1 - x)
        return s, (s - self.c) / self.R

    def split(self, X):
        n = self.n
        return [X[i * n:(i + 1) * n] for i in range(5)] + list(X[5 * n:5 * n + 3])

    # ---------------- shape residual -----------------
    def F(self, X, full=False):
        n, M = self.n, self.M
        V, E, h, B, K, be, d, rho = self.split(X)
        a, q, C, r, c, R = self.a, self.q, self.C, self.r, self.c, self.R
        w, y = self.w, self.y
        Ev, hv_, Bv, Kv, Vv = (fvals(f, M) for f in (E, h, B, K, V))
        Pp = 1 + q * (w - 1) * Ev
        Pm = 1 - q * Bv
        VPp = hv(V, (Pp - C) / r)
        VPm = hv(V, (Pm - C) / r)
        sm1, xm1 = np.sqrt(2.0), (np.sqrt(2.0) - c) / R
        sa, xa = self.rootc(a)
        sPp, xPp = self.rootc(-Pp)
        sPm, xPm = self.rootc(-Pm)
        saw, xaw = self.rootc(a * w)
        say, xay = self.rootc(a * y)
        sh, xh = self.rootc(hv_)
        Q1 = quot(K, xm1)
        Qa = quot(K, xa)
        f1 = Ev * Vv - VPp
        f2 = Bv - hv_ ** 2 * VPm
        f3 = -Ev * hv(Q1, xPp) / (R * (sPp + sm1)) - d * hv(Qa, xaw) / (R * (saw + sa))
        f4 = -Bv * hv(Q1, xPm) / (R * (sPm + sm1)) + d * (y - 1) * hv(Qa, xay) / (R * (say + sa))
        f5 = hv(K, xh) - rho * Kv
        sb, xb = self.rootc(be)
        g6 = hv(h, xb) - be
        g7 = hv(dcoef(K), xb) * (-1 / (2 * R * sb)) - 1
        g8 = hv(K, xm1) - a * d * hv(K, xa)
        vals = np.array([f1, f2, f3, f4, f5]).T
        if full:
            return vals, np.array([g6, g7, g8])
        return np.r_[fcoef(vals, n).T.ravel(), g6, g7, g8]

    # ------------- multiplication / composition pieces common to DF, D_ZG ----------
    def pieces(self, X):
        n, M = self.n, self.M
        V, E, h, B, K, be, d, rho = self.split(X)
        a, q, C, r, c, R = self.a, self.q, self.C, self.r, self.c, self.R
        w, y = self.w, self.y
        Ev, hv_, Bv, Kv, Vv = (fvals(f, M) for f in (E, h, B, K, V))
        Pp = 1 + q * (w - 1) * Ev
        Pm = 1 - q * Bv
        uPp, uPm = (Pp - C) / r, (Pm - C) / r
        dV = dcoef(V)
        dK = dcoef(K)
        sm1, xm1 = np.sqrt(2.0), (np.sqrt(2.0) - c) / R
        sa, xa = self.rootc(a)
        sPp, xPp = self.rootc(-Pp)
        sPm, xPm = self.rootc(-Pm)
        saw, xaw = self.rootc(a * w)
        say, xay = self.rootc(a * y)
        sh, xh = self.rootc(hv_)
        sb, xb = self.rootc(be)
        P = dict(V=V, E=E, h=h, B=B, K=K, be=be, d=d, rho=rho, Ev=Ev, hv=hv_, Bv=Bv, Kv=Kv, Vv=Vv,
                 Pp=Pp, Pm=Pm, uPp=uPp, uPm=uPm, VPp=hv(V, uPp), VPm=hv(V, uPm),
                 dVPp=hv(dV, uPp) / r, dVPm=hv(dV, uPm) / r,
                 KdPp=-hv(dK, xPp) / (2 * R * sPp), KdPm=-hv(dK, xPm) / (2 * R * sPm),
                 Kdh=-hv(dK, xh) / (2 * R * sh),
                 sm1=sm1, xm1=xm1, sa=sa, xa=xa, sPp=sPp, xPp=xPp, sPm=sPm, xPm=xPm, saw=saw, xaw=xaw,
                 say=say, xay=xay, sh=sh, xh=xh, sb=sb, xb=xb)
        Q1 = quot(K, xm1)
        Qa = quot(K, xa)
        P['DKaw'] = -hv(Qa, xaw) / (R * (saw + sa))        # [K]_a(aw)
        P['DKay'] = -hv(Qa, xay) / (R * (say + sa))        # [K]_a(ay)
        P['DKp'] = -hv(Q1, xPp) / (R * (sPp + sm1))        # [K]_{-1}(-P+)
        P['DKm'] = -hv(Q1, xPm) / (R * (sPm + sm1))        # [K]_{-1}(-P-)
        return P

    def colmat(self, vals):
        """vals: M x k values of images of basis vectors -> n x k coefficient matrix"""
        return fcoef(vals, self.n)

    def basis_at(self, u, k=None):
        k = k or self.n
        return np.power.outer(u, np.arange(k))   # M x k

    def divpow(self, x, m, k=None):
        """values (x^i - m^i)/(x-m), i<k, as M x k."""
        k = k or self.n
        out = np.zeros((len(x), k), complex)
        mp = 1.0 + 0j
        for i in range(1, k):
            out[:, i] = x * out[:, i - 1] + mp
            mp = mp * m
        return out

    def linear_blocks(self, P, lam, nu):
        """function-row operators.  Returns dict of n x n blocks (row, column) for the
        five function rows acting on (v,e,H,b,j), following A1 section 06 M and N."""
        n = self.n
        a, q, C, r, c, R = self.a, self.q, self.C, self.r, self.c, self.R
        w, y = self.w, self.y
        xi = self.xi
        Bas = self.basis_at(xi)          # own-disk basis values
        mv = lambda g: self.colmat(g[:, None] * Bas)
        comp = lambda g, u: self.colmat(g[:, None] * self.basis_at(u))
        Dm1 = lambda g, xx, s: self.colmat(g[:, None] * (-self.divpow(xx, P['xm1']) / (R * (s + P['sm1']))[:, None]))
        Da = lambda g, xx, s: self.colmat(g[:, None] * (-self.divpow(xx, P['xa']) / (R * (s + P['sa']))[:, None]))
        blk = {}
        one = np.ones(self.M)
        blk[0, 0] = mv(lam * P['Ev']) + comp(-nu * one, P['uPp'])
        blk[0, 1] = mv(P['Vv'] - q * (w - 1) * P['dVPp'])
        blk[1, 0] = comp(-nu * P['hv'] ** 2, P['uPm'])
        blk[1, 2] = mv(-2 * lam * P['hv'] * P['VPm'])
        blk[1, 3] = mv(1 + q * P['hv'] ** 2 * P['dVPm'])
        blk[2, 1] = mv(P['KdPp'])
        blk[2, 4] = Dm1(nu * P['Ev'], P['xPp'], P['sPp']) + Da(nu * P['d'] * one, P['xaw'], P['saw'])
        blk[3, 3] = mv(P['KdPm'])
        blk[3, 4] = Dm1(nu * P['Bv'], P['xPm'], P['sPm']) + Da(-nu * P['d'] * (y - 1), P['xay'], P['say'])
        blk[4, 2] = mv(P['Kdh'])
        blk[4, 4] = comp(one, P['xh']) - P['rho'] * np.eye(n)
        return blk

    def scalar_rows(self, P):
        """rows (H(beta), j'(beta), j(-1)-a d j(a)) on increments (v,e,H,b,j)."""
        n = self.n
        R = self.R
        xb, sb = P['xb'], P['sb']
        ii = np.arange(n)
        rH = xb ** ii
        rj = np.r_[0, ii[1:] * xb ** (ii[1:] - 1)] * (-1 / (2 * R * sb))
        rK = P['xm1'] ** ii - self.a * P['d'] * P['xa'] ** ii
        return rH, rj, rK

    def DF(self, X):
        n = self.n
        P = self.pieces(X)
        blk = self.linear_blocks(P, 1.0, 1.0)
        N = 5 * n + 3
        J = np.zeros((N, N), complex)
        for (i, k), m in blk.items():
            J[i * n:(i + 1) * n, k * n:(k + 1) * n] += m
        a, R = self.a, self.R
        y = self.y
        # scalar columns: beta, d, rho
        J[2 * n:3 * n, 5 * n + 1] = fcoef(P['DKaw'], n)
        J[3 * n:4 * n, 5 * n + 1] = fcoef(-(y - 1) * P['DKay'], n)
        J[4 * n:5 * n, 5 * n + 2] = fcoef(-P['Kv'], n)
        rH, rj, rK = self.scalar_rows(P)
        J[5 * n, 2 * n:3 * n] = rH
        J[5 * n + 1, 4 * n:5 * n] = rj
        J[5 * n + 2, 4 * n:5 * n] = rK
        K, h, be = P['K'], P['h'], P['be']
        xb, sb = P['xb'], P['sb']
        dxi = -1 / (2 * R * sb)
        ddxi = -1 / (4 * R * (1 - be) ** 1.5)
        hp = hv(dcoef(h), xb) * dxi
        Kpp = hv(dcoef(dcoef(K)), xb) * dxi ** 2 + hv(dcoef(K), xb) * ddxi
        J[5 * n, 5 * n] = hp - 1
        J[5 * n + 1, 5 * n] = Kpp
        J[5 * n + 2, 5 * n + 1] = -a * hv(K, P['xa'])
        return J

    # ------------- spectral system ----------------
    def G(self, X, Z, full=False):
        """A1 section 03 spectral rows, q-scaled rows 1-4, unscaled 5-8."""
        n, M = self.n, self.M
        P = self.pieces(X)
        v, e, H, b, j, bd, rd, ell = self.split_z(Z)
        a, q, C, r, c, R = self.a, self.q, self.C, self.r, self.c, self.R
        w, y = self.w, self.y
        vv, ev, Hv, bv, jv = (fvals(f, M) for f in (v, e, H, b, j))
        d, rho, be = P['d'], P['rho'], P['be']
        E, Bv, hv_ = P['Ev'], P['Bv'], P['hv']
        g1 = e_ = None
        g1 = ev * P['Vv'] + ell * E * vv - q * hv(v, P['uPp']) - q * P['dVPp'] * (w - 1) * (2 * E + ev)
        g2 = bv - 2 * ell * hv_ * P['VPm'] * Hv - q * hv_ ** 2 * hv(v, P['uPm']) + q * hv_ ** 2 * P['dVPm'] * (2 * Bv + bv)
        K = P['K']
        Q1j = quot(j, P['xm1'])
        Qaj = quot(j, P['xa'])
        jm1p = -hv(Q1j, P['xPp']) / (R * (P['sPp'] + P['sm1']))
        jm1m = -hv(Q1j, P['xPm']) / (R * (P['sPm'] + P['sm1']))
        jaw = -hv(Qaj, P['xaw']) / (R * (P['saw'] + P['sa']))
        jay = -hv(Qaj, P['xay']) / (R * (P['say'] + P['sa']))
        dxm1 = self.ddx_divm1(K, P, 'p')
        dxm1m = self.ddx_divm1(K, P, 'm')
        daw = self.dda_diva(K, P, w, 'w')
        day = self.dda_diva(K, P, y, 'y')
        qd = d * (q * rd / rho - 1)
        g3 = (P['KdPp'] * ev + q * E * jm1p - 2 * q * E ** 2 * (w - 1) * dxm1 + qd * P['DKaw']
              + q * d * jaw + a * d * daw)
        g4 = (P['KdPm'] * bv + q * Bv * jm1m + 2 * q * Bv ** 2 * dxm1m - qd * (y - 1) * P['DKay']
              - q * d * (y - 1) * jay - a * d * (y - 1) * day)
        g5 = hv(j, P['xh']) + P['Kdh'] * Hv - rd * P['Kv'] - rho * jv
        xb, sb = P['xb'], P['sb']
        dxi = -1 / (2 * R * sb)
        ddxi = -1 / (4 * R * (1 - be) ** 1.5)
        hp = hv(dcoef(P['h']), xb) * dxi
        Kpp = hv(dcoef(dcoef(K)), xb) * dxi ** 2 + hv(dcoef(K), xb) * ddxi
        Kpa = -hv(dcoef(K), P['xa']) / (2 * R * P['sa'])
        s6 = hv(H, xb) + (hp - 1) * bd
        s7 = hv(dcoef(j), xb) * dxi + Kpp * bd
        s8 = hv(j, P['xm1']) - a * d * hv(j, P['xa']) - a * d * rd / rho * hv(K, P['xa']) - d * Kpa
        vals = np.array([g1, g2, g3, g4, g5]).T
        if full:
            return vals, np.array([s6, s7, s8])
        return np.r_[fcoef(vals, n).T.ravel(), s6, s7, s8]

    def split_z(self, Z):
        return self.split(Z)

    def ddx_divm1(self, K, P, which):
        """d/dx [K]_{-1}(x) at x=-P(+/-), root coordinates."""
        R = self.R
        s, xx = (P['sPp'], P['xPp']) if which == 'p' else (P['sPm'], P['xPm'])
        Q = quot(K, P['xm1'])
        Qv, Qd = hv(Q, xx), hv(dcoef(Q), xx)
        return (Qd * (s + P['sm1']) / R - Qv) / (2 * R * s * (s + P['sm1']) ** 2)

    def dda_diva(self, K, P, t, which):
        """d/da [K]_a(a t) at fixed t (t = w or y), root coordinates."""
        R = self.R
        s, xx = (P['saw'], P['xaw']) if which == 'w' else (P['say'], P['xay'])
        sa, xa = P['sa'], P['xa']
        Q = quot(K, xa)
        Q2 = quot(Q, xa)
        D2 = hv(Q, xx)
        dD2 = hv(dcoef(Q), xx) * (-t / (2 * R * s)) + hv(Q2, xx) * (-1 / (2 * R * sa))
        ds = -t / (2 * s) - 1 / (2 * sa)
        return -dD2 / (R * (s + sa)) + D2 * ds / (R * (s + sa) ** 2)

    def DZG(self, X, Z):
        n = self.n
        P = self.pieces(X)
        v, e, H, b, j, bd, rd, ell = self.split_z(Z)
        blk = self.linear_blocks(P, ell, self.q)
        N = 5 * n + 3
        J = np.zeros((N, N), complex)
        for (i, k), m in blk.items():
            J[i * n:(i + 1) * n, k * n:(k + 1) * n] += m
        a, q, R = self.a, self.q, self.R
        y = self.y
        d, rho = P['d'], P['rho']
        M = self.M
        vv, Hv = fvals(v, M), fvals(H, M)
        # scalar columns: bdot, rdot, ell
        J[2 * n:3 * n, 5 * n + 1] = fcoef(q * d / rho * P['DKaw'], n)
        J[3 * n:4 * n, 5 * n + 1] = fcoef(-q * d / rho * (y - 1) * P['DKay'], n)
        J[4 * n:5 * n, 5 * n + 1] = fcoef(-P['Kv'], n)
        J[0:n, 5 * n + 2] = fcoef(P['Ev'] * vv, n)
        J[n:2 * n, 5 * n + 2] = fcoef(-2 * P['hv'] * P['VPm'] * Hv, n)
        rH, rj, rK = self.scalar_rows(P)
        J[5 * n, 2 * n:3 * n] = rH
        J[5 * n + 1, 4 * n:5 * n] = rj
        J[5 * n + 2, 4 * n:5 * n] = rK
        K, h, be = P['K'], P['h'], P['be']
        xb, sb = P['xb'], P['sb']
        dxi = -1 / (2 * R * sb)
        ddxi = -1 / (4 * R * (1 - be) ** 1.5)
        hp = hv(dcoef(h), xb) * dxi
        Kpp = hv(dcoef(dcoef(K)), xb) * dxi ** 2 + hv(dcoef(K), xb) * ddxi
        J[5 * n, 5 * n] = hp - 1
        J[5 * n + 1, 5 * n] = Kpp
        J[5 * n + 2, 5 * n + 1] = -a * d / rho * hv(K, P['xa'])
        return J


def old_predictor(z, n=80):
    """evaluate the 21 Dec float predictor (data/predictor-768-80.npy) at z, padded to n."""
    A = np.load(DATA / 'predictor-768-80.npy')
    zp = z ** np.arange(A.shape[0])
    row = zp @ A
    X = np.zeros(5 * n + 3, complex)
    Z = np.zeros(5 * n + 3, complex)
    for i in range(5):
        X[i * n:i * n + 80] = row[2 + 80 * i:2 + 80 * (i + 1)]
        Z[i * n:i * n + 80] = row[405 + 80 * i:405 + 80 * (i + 1)]
    X[5 * n:5 * n + 3] = row[402:405]
    Z[5 * n] = row[805]
    Z[5 * n + 1] = row[807]
    Z[5 * n + 2] = row[808]
    return X, Z, row[0], row[1]
