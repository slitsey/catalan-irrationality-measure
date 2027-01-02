"""Float construction of the compact operator T of A1 section 06 on the P-columns at one node
(proposal generation and discard probes only).  Names: Jcols (the §1 projection J), Edef, Hout, Cprop.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import fl
from basis import BV, BK


class TNode:
    """T on P-columns at a node; spatial samples Ms on each circle."""

    def __init__(self, z, X, Z, spectral, Ms, n=None):
        n = n or (len(X) - 3) // 5
        self.nd = nd = fl.Node(z, n, Ms)
        self.P = P = nd.pieces(X)
        self.spectral = spectral
        a, q = nd.a, nd.q
        self.lam, self.nu = (Z[-1], q) if spectral else (1.0, 1.0)
        self.X, self.Z = X, Z
        self.Ms = Ms

    def multipliers(self, P, w, y, xi_vals=None):
        nd = self.nd
        q = nd.q
        me = P['Vv'] - q * (w - 1) * P['dVPp']
        mb = 1 + q * P['hv'] ** 2 * P['dVPm']
        return me, mb

    def Minv(self, rhs, P, me, mb):
        f1, f2, f3, f4, f5 = rhs
        lam = self.lam
        e = f3 / P['KdPp']
        b = f4 / P['KdPm']
        v = (f1 - me * e) / (lam * P['Ev'])
        H = (f2 - mb * b) / (-2 * lam * P['hv'] * P['VPm'])
        j = (f5 - P['Kdh'] * H) / (-P['rho'])
        return v, e, H, b, j

    def inputs_N(self, P, w, y):
        """N applied to all 220 basis inputs: returns 5 arrays (Ms x 220)."""
        nd = self.nd
        nu = self.nu
        R, a = nd.R, nd.a
        nV, nK = BV.dim, BK.dim
        Ms = len(w)
        r1 = np.zeros((Ms, nV + nK), complex)
        r2 = np.zeros_like(r1); r3 = np.zeros_like(r1); r4 = np.zeros_like(r1); r5 = np.zeros_like(r1)
        bp = BV.values_f(P['uPp'])
        bm = BV.values_f(P['uPm'])
        r1[:, :nV] = -nu * bp
        r2[:, :nV] = -nu * (P['hv'] ** 2)[:, None] * bm
        Dp = BK.divided_f(P['xPp'], P['xm1']) * (-1 / (R * (P['sPp'] + P['sm1'])))[:, None]
        Dm = BK.divided_f(P['xPm'], P['xm1']) * (-1 / (R * (P['sPm'] + P['sm1'])))[:, None]
        Daw = BK.divided_f(P['xaw'], P['xa']) * (-1 / (R * (P['saw'] + P['sa'])))[:, None]
        Day = BK.divided_f(P['xay'], P['xa']) * (-1 / (R * (P['say'] + P['sa'])))[:, None]
        r3[:, nV:] = nu * (P['Ev'][:, None] * Dp + P['d'] * Daw)
        r4[:, nV:] = nu * (P['Bv'][:, None] * Dm - P['d'] * (y - 1)[:, None] * Day)
        bh = BK.values_f(P['xh'])
        r5[:, nV:] = bh
        return [r1, r2, r3, r4, r5]

    def scalar_cols(self, P, w, y):
        """D_col: 5 arrays Ms x 3."""
        nd = self.nd
        q, a = nd.q, nd.a
        Ms = len(w)
        cols = [np.zeros((Ms, 3), complex) for _ in range(5)]
        d, rho = P['d'], P['rho']
        if not self.spectral:
            cols[2][:, 1] = P['DKaw']
            cols[3][:, 1] = -(y - 1) * P['DKay']
            cols[4][:, 2] = -P['Kv']
        else:
            Zs = nd.split(self.Z)
            vv = fl.fvals(Zs[0], nd.M)
            Hv = fl.fvals(Zs[2], nd.M)
            cols[2][:, 1] = q * d / rho * P['DKaw']
            cols[3][:, 1] = -q * d / rho * (y - 1) * P['DKay']
            cols[4][:, 1] = -P['Kv']
            cols[0][:, 2] = P['Ev'] * vv
            cols[1][:, 2] = -2 * P['hv'] * P['VPm'] * Hv
        return cols

    def build(self):
        """returns dict with U-values (5 x Ms x 223) and scalar rows of T (3 x 223)."""
        nd, P = self.nd, self.P
        w, y = nd.w, nd.y
        me, mb = self.multipliers(P, w, y)
        Nin = self.inputs_N(P, w, y)
        Dc = self.scalar_cols(P, w, y)
        rhs = [-np.hstack([Nin[i], Dc[i]]) for i in range(5)]
        Uv = self.Minv(rhs, P, *(m[:, None] for m in (me, mb)) ) if False else None
        Pm = {k: (v[:, None] if isinstance(v, np.ndarray) and v.shape == w.shape else v) for k, v in P.items()}
        Uvals = self.Minv(rhs, Pm, me[:, None], mb[:, None])
        # H_out(beta): evaluate the pointwise solve at y = beta (interior point of the y-disk)
        Hb = self.H_at_beta()
        nV, nK = BV.dim, BK.dim
        R, a = nd.R, nd.a
        bx, dbx = BK.values_f(np.array([P['xb']]), deriv=True)
        dxi = -1 / (2 * R * P['sb'])
        CK = np.zeros((3, 223), complex)
        CK[1, nV:nV + nK] = dbx[0] * dxi
        b1 = BK.values_f(np.array([P['xm1']]))
        ba = BK.values_f(np.array([P['xa']]))
        CK[2, nV:nV + nK] = b1[0] - a * P['d'] * ba[0]
        Jsc = self.Jscalar()
        Tsc = -CK
        Tsc[0, :] -= Hb
        Tsc[:, 220:] += np.eye(3) - Jsc
        return Uvals, Tsc

    def Jscalar(self):
        nd, P = self.nd, self.P
        R, a = nd.R, nd.a
        K, h, be = P['K'], P['h'], P['be']
        xb, sb = P['xb'], P['sb']
        dxi = -1 / (2 * R * sb)
        ddxi = -1 / (4 * R * (1 - be) ** 1.5)
        hp = fl.hv(fl.dcoef(h), xb) * dxi
        Kpp = fl.hv(fl.dcoef(fl.dcoef(K)), xb) * dxi ** 2 + fl.hv(fl.dcoef(K), xb) * ddxi
        Ka = fl.hv(K, P['xa'])
        J = np.zeros((3, 3), complex)
        J[0, 0] = hp - 1
        J[1, 0] = Kpp
        J[2, 1] = -a * Ka * (P['d'] / P['rho'] if self.spectral else 1.0)
        return J

    def H_at_beta(self):
        """row of H_out(beta) over the 223 inputs (pointwise formula at xi_beta on the y-disk)."""
        nd, P = self.nd, self.P
        xb = P['xb']
        be = P['be']
        sub = fl.Node(nd.z, nd.n, 4)
        # one-point versions of the y-disk quantities
        a, q, C, r, c, R = nd.a, nd.q, nd.C, nd.r, nd.c, nd.R
        hb = fl.hv(P['h'], xb); Bb = fl.hv(P['B'], xb); Kb = fl.hv(P['K'], xb)
        y = np.array([be])
        Pm = 1 - q * Bb
        uPm = (Pm - C) / r
        VPm = fl.hv(P['V'], uPm); dVPm = fl.hv(fl.dcoef(P['V']), uPm) / r
        sPm, xPm = nd.rootc(-Pm)
        say, xay = nd.rootc(a * y)
        sh, xh = nd.rootc(hb)
        KdPm = -fl.hv(fl.dcoef(P['K']), xPm) / (2 * R * sPm)
        Qa = fl.quot(P['K'], P['xa'])
        DKay = -fl.hv(Qa, xay) / (R * (say + P['sa']))
        nu, lam = self.nu, self.lam
        nV, nK = BV.dim, BK.dim
        bm = BV.values_f(np.array([uPm]))
        Dm = BK.divided_f(np.array([xPm]), P['xm1']) * (-1 / (R * (sPm + P['sm1'])))
        Day = BK.divided_f(xay, P['xa']) * (-1 / (R * (say + P['sa'])))
        f2 = np.zeros(223, complex); f4 = np.zeros(223, complex)
        f2[:nV] = nu * hb ** 2 * bm[0]
        f4[nV:nV + nK] = -nu * (Bb * Dm[0] - P['d'] * (be - 1) * Day[0])
        d, rho = P['d'], P['rho']
        if not self.spectral:
            f4[221] = (be - 1) * DKay[0]
        else:
            Zs = nd.split(self.Z)
            Hval = fl.hv(Zs[2], xb)
            f4[221] = q * d / rho * (be - 1) * DKay[0]
            f2[222] = 2 * hb * VPm * Hval
        bvar = f4 / KdPm
        mb = 1 + q * hb ** 2 * dVPm
        return (f2 - mb * bvar) / (-2 * lam * hb * VPm)


def project(vals, B):
    """vals: Ms x k values on the unit circle. Returns (P-coefficients (B.dim x k), total H2 norm^2 per column)."""
    Ms = vals.shape[0]
    co = np.fft.fft(vals, axis=0) / Ms           # interpolating polynomial coefficients
    xi = np.exp(2j * np.pi * np.arange(Ms) / Ms)
    bas = B.values_f(xi)
    bco = np.fft.fft(bas, axis=0) / Ms            # Taylor coefficients of basis (first Ms)
    low = bco.conj().T @ co
    return low, np.sum(abs(co) ** 2, axis=0)
