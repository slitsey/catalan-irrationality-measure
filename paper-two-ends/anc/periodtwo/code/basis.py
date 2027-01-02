"""Real orthonormal Takenaka-Malmquist coordinates of the model spaces of A3 §4 (kept zeros first,
conjugate pairs consecutive).  After the preceding real inner factor B_prev, a pair (g, conj g) spans
B_prev * {1, u} / D(u), D(u) = (1 - conj(g) u)(1 - g u) = 1 - 2 Re(g) u + |g|^2 u^2, and the two real numerators
are orthonormalised exactly (Gram matrix from the Szego kernel <k_a, k_b> = 1/(1 - conj(a) b)); a real zero g gives
B_prev * sqrt(1-g^2)/(1 - g u).  Float (numpy) versions for proposals, Arb versions for the certificate.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import numpy as np
from flint import acb, arb, acb_poly, fmpq, ctx

VTAB = [(fmpq(1, 2), 0, 6, 2), (fmpq(89, 100), fmpq(16, 100), 14, 14), (fmpq(62, 100), fmpq(43, 100), 9, 9),
        (fmpq(34, 100), fmpq(76, 100), 11, 11), (fmpq(13, 100), fmpq(69, 100), 7, 7), (fmpq(0), 0, 12, 0)]
KTAB = [(fmpq(0), 0, 38, 6), (fmpq(-76, 100), 0, 12, 12), (fmpq(-76, 100), fmpq(22, 100), 11, 11), (fmpq(76, 100), 0, 14, 14),
        (fmpq(61, 100), fmpq(42, 100), 10, 10), (fmpq(12, 100), fmpq(67, 100), 7, 7)]
# column order: kept (Jcols) first, in table order, each centre repeated by its J multiplicity; then dropped.


def items(tab):
    kept, drop = [], []
    for re_, im_, mP, mJ in tab:
        for i in range(mP):
            (kept if i < mJ else drop).append((re_, im_))
    return kept + drop, len(kept)


class Basis:
    def __init__(self, tab):
        self.items, self.nkept_items = items(tab)
        self.dim = sum(2 if im != 0 else 1 for _, im in self.items)
        self.nkept = sum(2 if im != 0 else 1 for _, im in self.items[:self.nkept_items])
        self._ball_prec = None

    # ---------------- exact numerators (balls) ----------------
    def ball_data(self):
        if self._ball_prec == ctx.prec:
            return self._bd
        bd = []
        for re_, im_ in self.items:
            g = acb(arb(re_), arb(im_))
            if im_ == 0:
                s = (1 - g.real * g.real).sqrt()
                bd.append(('r', g, s))
            else:
                gb = g.conjugate()
                k = lambda a, b: 1 / (1 - a.conjugate() * b)
                A, B = gb / (gb - g), -g / (gb - g)
                A2 = 1 / (gb - g)
                B2 = -A2
                def ip(x1, y1, x2, y2):
                    # <x1 k_g + y1 k_gb, x2 k_g + y2 k_gb>, <k_a,k_b> = k_a(b) = 1/(1-conj(a) b)
                    return (x1 * x2.conjugate() * k(g, g) + x1 * y2.conjugate() * k(g, gb)
                            + y1 * x2.conjugate() * k(gb, g) + y1 * y2.conjugate() * k(gb, gb))
                G11 = ip(A, B, A, B).real
                G12 = ip(A2, B2, A, B).real
                G22 = ip(A2, B2, A2, B2).real
                n1 = G11.sqrt()
                c1 = 1 / n1                                   # phi1 = c1 / D
                t = G12 / G11                                 # u/D - t/D orthogonal to 1/D
                n2 = (G22 - G12 * G12 / G11).sqrt()
                bd.append(('p', g, (c1, -t / n2, 1 / n2)))    # phi2 = (a2 + b2 u)/D
        self._bd, self._ball_prec = bd, ctx.prec
        return bd

    def float_data(self):
        if getattr(self, '_fd', None) is not None:
            return self._fd
        bd = self.ball_data()
        out = []
        for kind, g, d in bd:
            gc = complex(float(g.real.mid()), float(g.imag.mid()))
            if kind == 'r':
                out.append(('r', gc.real, float(d.mid())))
            else:
                out.append(('p', gc, tuple(float(x.mid()) for x in d)))
        self._fd = out
        return out

    # ---------------- float evaluation ----------------
    def values_f(self, u, deriv=False):
        """u: complex array -> (u.shape + (dim,)) values (and derivatives)."""
        u = np.asarray(u, complex)
        out = np.zeros(u.shape + (self.dim,), complex)
        dout = np.zeros_like(out) if deriv else None
        pre = np.ones_like(u); dpre = np.zeros_like(u)
        col = 0
        for kind, g, d in self.float_data():
            if kind == 'r':
                den = 1 - g * u
                f = d / den; df = d * g / den ** 2
                out[..., col] = pre * f
                if deriv: dout[..., col] = dpre * f + pre * df
                col += 1
                b = (u - g) / den; db = (1 - g * g) / den ** 2
            else:
                c1, a2, b2 = d
                gr, g2 = g.real, abs(g) ** 2
                D = 1 - 2 * gr * u + g2 * u * u
                dD = -2 * gr + 2 * g2 * u
                for num, dnum in ((c1, 0.0), (a2 + b2 * u, b2)):
                    f = num / D; df = (dnum * D - num * dD) / D ** 2
                    out[..., col] = pre * f
                    if deriv: dout[..., col] = dpre * f + pre * df
                    col += 1
                bg = (u - g) / (1 - np.conj(g) * u); bgb = (u - np.conj(g)) / (1 - g * u)
                dbg = (1 - g2) / (1 - np.conj(g) * u) ** 2; dbgb = (1 - g2) / (1 - g * u) ** 2
                b = bg * bgb; db = dbg * bgb + bg * dbgb
            dpre = dpre * b + pre * db
            pre = pre * b
        return (out, dout) if deriv else out

    def divided_f(self, x, m):
        """[phi](x, m) = (phi(x)-phi(m))/(x-m), x array, m scalar; product rule recurrence (no cancellation)."""
        x = np.asarray(x, complex)
        out = np.zeros(x.shape + (self.dim,), complex)
        px = np.ones_like(x); pm = 1.0 + 0j; dp = np.zeros_like(x)
        col = 0
        for kind, g, d in self.float_data():
            if kind == 'r':
                gx, gm = d / (1 - g * x), d / (1 - g * m)
                dg = d * g / ((1 - g * x) * (1 - g * m))
                out[..., col] = dp * gx + pm * dg
                col += 1
                bx, bm = (x - g) / (1 - g * x), (m - g) / (1 - g * m)
                dbx = (1 - g * g) / ((1 - g * x) * (1 - g * m))
            else:
                c1, a2, b2 = d
                gr, g2 = g.real, abs(g) ** 2
                Dx, Dm = 1 - 2 * gr * x + g2 * x * x, 1 - 2 * gr * m + g2 * m * m
                dD = -2 * gr + g2 * (x + m)
                for na, nb in ((c1, 0.0), (a2, b2)):
                    fx, fm = (na + nb * x) / Dx, (na + nb * m) / Dm
                    df = (nb - fm * dD) / Dx
                    out[..., col] = dp * fx + pm * df
                    col += 1
                gc = np.conj(g)
                b1x, b1m = (x - g) / (1 - gc * x), (m - g) / (1 - gc * m)
                b2x, b2m = (x - gc) / (1 - g * x), (m - gc) / (1 - g * m)
                d1 = (1 - g2) / ((1 - gc * x) * (1 - gc * m))
                d2 = (1 - g2) / ((1 - g * x) * (1 - g * m))
                bx, bm = b1x * b2x, b1m * b2m
                dbx = d1 * b2x + b1m * d2
            dp = dp * bx + pm * dbx
            px = px * bx
            pm = pm * bm
        return out

    # ---------------- ball evaluation (lists of acb points) ----------------
    def values_b(self, u, deriv=False):
        """u: acb point -> list of dim acb values (and derivatives)."""
        out, dout = [], []
        pre, dpre = acb(1), acb(0)
        for kind, g, d in self.ball_data():
            if kind == 'r':
                den = 1 - g * u
                f = d / den; df = d * g / (den * den)
                out.append(pre * f)
                if deriv: dout.append(dpre * f + pre * df)
                b = (u - g) / den; db = (1 - g * g) / (den * den)
            else:
                c1, a2, b2 = d
                gc = g.conjugate()
                gr, g2 = g.real, (g * gc).real
                D = 1 - 2 * gr * u + g2 * u * u
                dD = -2 * gr + 2 * g2 * u
                for num, dnum in ((acb(c1), acb(0)), (a2 + b2 * u, acb(b2))):
                    f = num / D
                    out.append(pre * f)
                    if deriv: dout.append(dpre * f + pre * (dnum * D - num * dD) / (D * D))
                den1, den2 = 1 - gc * u, 1 - g * u
                bg, bgb = (u - g) / den1, (u - gc) / den2
                b = bg * bgb
                db = (1 - g2) / (den1 * den1) * bgb + bg * (1 - g2) / (den2 * den2)
            dpre = dpre * b + pre * db
            pre = pre * b
        return (out, dout) if deriv else out

    def m_side(self, m):
        """the m-dependent factors of divided_b, computed once per endpoint m (reused over all points x)."""
        key = (ctx.prec, m.mid().str(30), m.rad().str(5))
        if getattr(self, '_mkey', None) == key:
            return self._mside
        res = []
        for kind, g, d in self.ball_data():
            if kind == 'r':
                em = 1 - g * m
                res.append((em, (m - g) / em))
            else:
                c1, a2, b2 = d
                gc = g.conjugate()
                gr, g2 = g.real, (g * gc).real
                Dm = 1 - 2 * gr * m + g2 * m * m
                e1m, e2m = 1 - gc * m, 1 - g * m
                b1m, b2m = (m - g) / e1m, (m - gc) / e2m
                fms = [(acb(na) + acb(nb) * m) / Dm for na, nb in ((c1, 0), (a2, b2))]
                res.append((Dm, fms, e1m, e2m, b1m, b2m, b1m * b2m))
        self._mkey, self._mside = key, res
        return res

    def divided_b(self, x, m):
        out = []
        ms = self.m_side(m)
        px, pm, dp = acb(1), acb(1), acb(0)
        for idx, (kind, g, d) in enumerate(self.ball_data()):
            if kind == 'r':
                em, bm = ms[idx]
                ex = 1 - g * x
                gx = d / ex
                dg = d * g / (ex * em)
                out.append(dp * gx + pm * dg)
                bx = (x - g) / ex
                dbx = (1 - g * g) / (ex * em)
            else:
                c1, a2, b2 = d
                Dm, fms, e1m, e2m, b1m, b2m, bm = ms[idx]
                gc = g.conjugate()
                gr, g2 = g.real, (g * gc).real
                Dx = 1 - 2 * gr * x + g2 * x * x
                dD = -2 * gr + g2 * (x + m)
                for (na, nb), fm in zip(((acb(c1), acb(0)), (acb(a2), acb(b2))), fms):
                    fx = (na + nb * x) / Dx
                    out.append(dp * fx + pm * (nb - fm * dD) / Dx)
                e1x, e2x = 1 - gc * x, 1 - g * x
                b1x, b2x = (x - g) / e1x, (x - gc) / e2x
                bx = b1x * b2x
                dbx = (1 - g2) / (e1x * e1m) * b2x + b1m * (1 - g2) / (e2x * e2m)
            dp = dp * bx + pm * dbx
            px = px * bx
            pm = pm * bm
        return out

    def divided_b_ref(self, x, m):
        """reference (un-hoisted) version, kept for the regression check of divided_b."""
        out = []
        px, pm, dp = acb(1), acb(1), acb(0)
        for kind, g, d in self.ball_data():
            if kind == 'r':
                ex, em = 1 - g * x, 1 - g * m
                gx = d / ex
                dg = d * g / (ex * em)
                out.append(dp * gx + pm * dg)
                bx, bm = (x - g) / ex, (m - g) / em
                dbx = (1 - g * g) / (ex * em)
            else:
                c1, a2, b2 = d
                gc = g.conjugate()
                gr, g2 = g.real, (g * gc).real
                Dx, Dm = 1 - 2 * gr * x + g2 * x * x, 1 - 2 * gr * m + g2 * m * m
                dD = -2 * gr + g2 * (x + m)
                for na, nb in ((acb(c1), acb(0)), (acb(a2), acb(b2))):
                    fx, fm = (na + nb * x) / Dx, (na + nb * m) / Dm
                    out.append(dp * fx + pm * (nb - fm * dD) / Dx)
                e1x, e1m, e2x, e2m = 1 - gc * x, 1 - gc * m, 1 - g * x, 1 - g * m
                b1x, b1m, b2x, b2m = (x - g) / e1x, (m - g) / e1m, (x - gc) / e2x, (m - gc) / e2m
                bx, bm = b1x * b2x, b1m * b2m
                dbx = (1 - g2) / (e1x * e1m) * b2x + b1m * (1 - g2) / (e2x * e2m)
            dp = dp * bx + pm * dbx
            px = px * bx
            pm = pm * bm
        return out

    def taylor_b(self, L):
        """first L Taylor coefficients of every basis function (exact truncated series), list of lists."""
        def trunc(p):
            c = p.coeffs()[:L]
            return acb_poly(c + [acb(0)] * (L - len(c)))

        def inv_lin(g):      # 1/(1 - g u) = sum g^k u^k
            c, gk = [], acb(1)
            for _ in range(L):
                c.append(gk); gk = gk * g
            return acb_poly(c)

        def mul(p, q):
            return trunc(p * q)
        res = []
        pre = acb_poly([acb(1)])
        for kind, g, d in self.ball_data():
            if kind == 'r':
                res.append(mul(pre, inv_lin(g) * d))
                b = mul(acb_poly([-g, acb(1)]), inv_lin(g))
            else:
                c1, a2, b2 = d
                gc = g.conjugate()
                iD = mul(inv_lin(gc), inv_lin(g))
                res.append(mul(pre, iD * c1))
                res.append(mul(pre, mul(acb_poly([acb(a2), acb(b2)]), iD)))
                b = mul(mul(acb_poly([-g, acb(1)]), inv_lin(gc)), mul(acb_poly([-gc, acb(1)]), inv_lin(g)))
            pre = mul(pre, b)
        return [[p.coeffs()[k] if k < len(p.coeffs()) else acb(0) for k in range(L)] for p in res]


BV = Basis(VTAB)
BK = Basis(KTAB)
