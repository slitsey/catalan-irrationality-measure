"""Arb/acb implementation of the A1 section 03 systems F and G at one parameter point,
from spatial samples.  The same formulas as fl.py (proposal generator), written once
for balls.  Used (i) to refine proposals at nodes (midpoints only), and (ii) by the
certificate scripts, where every quantity is a rigorous enclosure.

Exact data: frame rows and A are decimal strings, parsed exactly (fmpq) and enclosed.
"""
import sys
from pathlib import Path
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import math
from flint import acb, arb, arb_poly, fmpq, fmpz, ctx
from flint import acb_poly as _flint_acb_poly


def _mid(c):
    return acb(c.real.mid(), c.imag.mid())


def _guard_prec(n, M):
    """working precision absorbing the growth (sqrt2 max(1, M))^n of rectangular balls in an n-step recurrence."""
    return ctx.prec + 24 + int(n * math.log2(math.sqrt(2) * max(1.0, M))) + 1


def horner_gamma(n):
    """a-posteriori bound factor for Horner in midpoint arithmetic at the working precision p.  Each step u*acc + c
    is one complex multiplication and one addition; with at most three roundings of 2^-p per real part, every step has
    relative error below 2^(4-p) in modulus (generously), hence |computed - exact| <= gamma_{2n} sum_j |c_j| |u|^j with
    gamma_k = k v/(1 - k v), v = 2^(4-p) (Higham, Accuracy and Stability of Numerical Algorithms, section 5.1,
    with the complex rounding unit enlarged).  k = 8n is used for further room."""
    v = arb(2) ** (4 - ctx.prec)
    k = 8 * n
    return (k * v / (1 - k * v)).upper()


class acb_poly:
    """polynomial with acb coefficients, evaluated without ball wrapping: Horner on exact midpoints at the working
    precision, the computed midpoint taken with the a-posteriori rounding bound gamma_{4n} sum |c_j| |u0|^j, plus the
    coefficient radii sum_j rad_j R^j and the point radius times sum_j j |c_j| R^(j-1), R = |mid| + rad (Taylor bound
    on the disk).  Replaces flint's acb_poly in this module (ball radii of long Horner chains at a rotated argument grow
    by up to sqrt2 per step, so the balls returned by flint are discarded and only their midpoints are used)."""

    def __init__(self, coefs):
        coefs = list(coefs) or [acb(0)]
        mids = [_mid(acb(c)) for c in coefs]
        self.n = len(mids)
        self.p = _flint_acb_poly(mids)
        self.rad = arb_poly([(acb(c) - mc).abs_upper().upper() for c, mc in zip(coefs, mids)])
        self.dabs = arb_poly([(mc.abs_upper() * j).upper() for j, mc in enumerate(mids)][1:] or [arb(0)])
        self.absc = arb_poly([mc.abs_upper().upper() for mc in mids])
        self._cache = {}

    def __call__(self, t):
        t = acb(t)
        u0 = _mid(t)
        rU = (t - u0).abs_upper().upper()
        R = (u0.abs_upper() + rU).upper()
        v = _mid(self.p(u0))
        dab, rad_, absc = self._sums(R)            # R >= |u0|: all three sums are increasing in the radius
        e = (rU * dab + rad_ + horner_gamma(self.n) * absc).upper()
        return v + acb(arb(0, e), arb(0, e))

    def _sums(self, R):
        """(sum j|c_j| R'^(j-1), sum rad_j R'^j, sum |c_j| R'^j) at R' = R rounded up to a multiple of 2^-12
        (monotone in R, so the values at R' bound those at R); cached per R'."""
        key = int(math.ceil(float(R.upper().mid()) * 4096 * (1 + 1e-12))) + 1
        c = self._cache.get(key)
        if c is None:
            Rg = arb(fmpq(key, 4096))
            c = (self.dabs(Rg).upper(), self.rad(Rg).upper(), self.absc(Rg).upper())
            self._cache[key] = c
        return c
HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data'


def dec(s):
    """exact rational of a decimal string (handles exponents)."""
    s = s.strip()
    if 'e' in s or 'E' in s:
        m, e = s.lower().split('e')
        e = int(e)
    else:
        m, e = s, 0
    neg = m.startswith('-')
    m = m.lstrip('+-')
    if '.' in m:
        ip, fp = m.split('.')
    else:
        ip, fp = m, ''
    num = int((ip or '0') + fp)
    den_exp = len(fp) - e
    if den_exp >= 0:
        q = fmpq(num, 10 ** den_exp)
    else:
        q = fmpq(num * 10 ** (-den_exp), 1)
    return -q if neg else q


def load_rows_exact(name):
    return [[dec(t) for t in line.split()] for line in (DATA / name).read_text().split('\n') if line.strip()]


FRAME_Q = load_rows_exact('moving-frame.txt')
A_Q = load_rows_exact('trial-512-68.txt')[0]


def poly_q(coefs):
    return acb_poly([acb(arb(c)) for c in coefs])


class V:
    """elementwise vector of acb."""
    __slots__ = ('x',)

    def __init__(self, x):
        self.x = list(x)

    def __len__(self):
        return len(self.x)

    def _op(self, o, f):
        if isinstance(o, V):
            return V([f(a, b) for a, b in zip(self.x, o.x)])
        return V([f(a, o) for a in self.x])

    def __add__(self, o): return self._op(o, lambda a, b: a + b)
    def __radd__(self, o): return self._op(o, lambda a, b: b + a)
    def __sub__(self, o): return self._op(o, lambda a, b: a - b)
    def __rsub__(self, o): return self._op(o, lambda a, b: b - a)
    def __mul__(self, o): return self._op(o, lambda a, b: a * b)
    def __rmul__(self, o): return self._op(o, lambda a, b: b * a)
    def __truediv__(self, o): return self._op(o, lambda a, b: a / b)
    def __rtruediv__(self, o): return self._op(o, lambda a, b: b / a)
    def __neg__(self): return V([-a for a in self.x])
    def __pow__(self, k): return V([a ** k for a in self.x])

    def sqrt(self):
        return V([a.sqrt() for a in self.x])


def peval(poly, pts):
    return V([poly(t) for t in pts.x])


def vals_of(coefs, M):
    """values at xi_m = exp(2 pi i m/M) from coefficient list (len <= M)."""
    assert len(coefs) <= M, ("vals_of needs M >= number of coefficients", len(coefs), M)   # 31 Dec 22:26 guard
    pad = list(coefs) + [acb(0)] * (M - len(coefs))
    out = acb.dft(pad, True)
    return V([t * M for t in out])


def coefs_of(vals, n):
    M = len(vals)
    out = acb.dft(vals.x)
    return [t / M for t in out[:n]]


def quot(poly_coefs, m):
    """coefficients of (k(x)-k(m))/(x-m), synthetic division, without ball wrapping: the recurrence runs on exact
    midpoints at a guard precision; the coefficient radii and the radius of m enter through the nonnegative real
    recurrences Rad_{i-1} = rad_i + M Rad_i, Abs_{i-1} = |c_i| + M Abs_i, Der_{i-1} = Abs_i + M Der_i (M = |m| upper);
    the midpoint recurrence's rounding is bounded by gamma_{4n} Abs_{i-1} (same argument as Horner)."""
    n = len(poly_coefs)
    m = acb(m)
    mm = _mid(m)
    rm = (m - mm).abs_upper().upper()
    M = (mm.abs_upper() + rm).upper()
    mids = [_mid(acb(c)) for c in poly_coefs]
    rads = [(acb(c) - mc).abs_upper().upper() for c, mc in zip(poly_coefs, mids)]
    accs = [None] * (n - 1)
    accv = acb(0)
    for i in range(n - 1, 0, -1):
        accv = _mid(mids[i] + mm * accv)          # midpoint arithmetic; rounding charged below (gamma Abs)
        accs[i - 1] = accv
    gam = horner_gamma(n)
    q = [None] * (n - 1)
    Rad = arb(0); Abs = arb(0); Der = arb(0)
    for i in range(n - 1, 0, -1):
        Der = (Abs + M * Der).upper()
        Rad = (rads[i] + M * Rad).upper()
        Abs = (mids[i].abs_upper() + M * Abs).upper()
        e = (Rad + rm * Der + gam * Abs).upper()
        q[i - 1] = accs[i - 1] + acb(arb(0, e), arb(0, e))
    return q


def dco(c):
    return [c[i] * i for i in range(1, len(c))]


class Frame:
    def __init__(self, z):
        c, C, lR, lr = [poly_q(r) for r in FRAME_Q]
        self.a = poly_q(A_Q)(z)
        self.C = C(z)
        self.r = lr(z).exp()
        self.c = c(z)
        self.R = lR(z).exp()


class Node:
    def __init__(self, z, n, M):
        self.z = acb(z)
        self.n, self.M = n, M
        fr = Frame(self.z)
        self.a, self.C, self.r, self.c, self.R = fr.a, fr.C, fr.r, fr.c, fr.R
        self.q = self.a * self.a
        self.xi = V([acb(arb(fmpq(2 * m, M))).exp_pi_i() for m in range(M)])
        self.w = self.C + self.r * self.xi
        cy = self.c + self.R * self.xi
        self.y = 1 - cy * cy
        self.s2 = arb(2).sqrt()

    def rootc(self, x):
        if isinstance(x, V):
            s = (1 - x).sqrt()
            return s, (s - self.c) / self.R
        s = (1 - x).sqrt()
        return s, (s - self.c) / self.R

    def split(self, X):
        n = self.n
        return [X[i * n:(i + 1) * n] for i in range(5)] + list(X[5 * n:5 * n + 3])

    def pieces(self, X):
        n, M = self.n, self.M
        Vc, Ec, hc, Bc, Kc, be, d, rho = self.split(X)
        a, q, C, r, c, R = self.a, self.q, self.C, self.r, self.c, self.R
        w, y = self.w, self.y
        Ev, hv, Bv, Kv, Vv = (vals_of(f, M) for f in (Ec, hc, Bc, Kc, Vc))
        Pp = 1 + q * (w - 1) * Ev
        Pm = 1 - q * Bv
        uPp, uPm = (Pp - C) / r, (Pm - C) / r
        Vp, Kp = acb_poly(Vc), acb_poly(Kc)
        dVp, dKp = acb_poly(dco(Vc)), acb_poly(dco(Kc))
        sm1 = acb(self.s2)
        xm1 = (sm1 - c) / R
        sa, xa = self.rootc(a)
        sPp, xPp = self.rootc(-Pp)
        sPm, xPm = self.rootc(-Pm)
        saw, xaw = self.rootc(a * w)
        say, xay = self.rootc(a * y)
        sh, xh = self.rootc(hv)
        sb, xb = self.rootc(be)
        P = dict(Vc=Vc, Ec=Ec, hc=hc, Bc=Bc, Kc=Kc, be=be, d=d, rho=rho, Ev=Ev, hv=hv, Bv=Bv, Kv=Kv,
                 Vv=Vv, Pp=Pp, Pm=Pm, uPp=uPp, uPm=uPm, Kp=Kp, Vp=Vp,
                 sm1=sm1, xm1=xm1, sa=sa, xa=xa, sPp=sPp, xPp=xPp, sPm=sPm, xPm=xPm,
                 saw=saw, xaw=xaw, say=say, xay=xay, sh=sh, xh=xh, sb=sb, xb=xb)
        P['VPp'] = peval(Vp, uPp)
        P['VPm'] = peval(Vp, uPm)
        P['dVPp'] = peval(dVp, uPp) / r
        P['dVPm'] = peval(dVp, uPm) / r
        P['KdPp'] = -peval(dKp, xPp) / (2 * R * sPp)
        P['KdPm'] = -peval(dKp, xPm) / (2 * R * sPm)
        P['Kdh'] = -peval(dKp, xh) / (2 * R * sh)
        P['Kh'] = peval(Kp, xh)
        Q1 = acb_poly(quot(Kc, xm1))
        Qa = acb_poly(quot(Kc, xa))
        P['Q1'], P['Qa'] = Q1, Qa
        P['DKaw'] = -peval(Qa, xaw) / (R * (saw + sa))
        P['DKay'] = -peval(Qa, xay) / (R * (say + sa))
        P['DKp'] = -peval(Q1, xPp) / (R * (sPp + sm1))
        P['DKm'] = -peval(Q1, xPm) / (R * (sPm + sm1))
        return P

    def F(self, X, P=None):
        """returns (five value-vectors of the function rows, three scalars)."""
        P = P or self.pieces(X)
        a, R = self.a, self.R
        y = self.y
        f1 = P['Ev'] * P['Vv'] - P['VPp']
        f2 = P['Bv'] - P['hv'] * P['hv'] * P['VPm']
        f3 = P['Ev'] * P['DKp'] + P['d'] * P['DKaw']
        f4 = P['Bv'] * P['DKm'] - P['d'] * (y - 1) * P['DKay']
        f5 = P['Kh'] - P['rho'] * P['Kv']
        xb, sb, be = P['xb'], P['sb'], P['be']
        g6 = acb_poly(P['hc'])(xb) - be
        g7 = acb_poly(dco(P['Kc']))(xb) * (-1 / (2 * R * sb)) - 1
        g8 = P['Kp'](P['xm1']) - a * P['d'] * P['Kp'](P['xa'])
        return [f1, f2, f3, f4, f5], [g6, g7, g8]

    def G(self, X, Z, P=None):
        n, M = self.n, self.M
        P = P or self.pieces(X)
        vc, ec, Hc, bc, jc, bd, rd, ell = self.split(Z)
        a, q, C, r, c, R = self.a, self.q, self.C, self.r, self.c, self.R
        w, y = self.w, self.y
        vv, ev, Hv, bv, jv = (vals_of(f, M) for f in (vc, ec, Hc, bc, jc))
        d, rho, be = P['d'], P['rho'], P['be']
        E, Bv, hv = P['Ev'], P['Bv'], P['hv']
        vp = acb_poly(vc)
        g1 = ev * P['Vv'] + ell * E * vv - q * peval(vp, P['uPp']) - q * P['dVPp'] * (w - 1) * (2 * E + ev)
        g2 = bv - 2 * ell * hv * P['VPm'] * Hv - q * hv * hv * peval(vp, P['uPm']) + q * hv * hv * P['dVPm'] * (2 * Bv + bv)
        Kc = P['Kc']
        Q1j = acb_poly(quot(jc, P['xm1']))
        Qaj = acb_poly(quot(jc, P['xa']))
        jm1p = -peval(Q1j, P['xPp']) / (R * (P['sPp'] + P['sm1']))
        jm1m = -peval(Q1j, P['xPm']) / (R * (P['sPm'] + P['sm1']))
        jaw = -peval(Qaj, P['xaw']) / (R * (P['saw'] + P['sa']))
        jay = -peval(Qaj, P['xay']) / (R * (P['say'] + P['sa']))
        Q1 = P['Q1']
        Q1d = acb_poly(dco(quot(Kc, P['xm1'])))

        def ddx(s, xx):
            Qv, Qd = peval(Q1, xx), peval(Q1d, xx)
            return (Qd * (s + P['sm1']) / R - Qv) / (2 * R * s * (s + P['sm1']) * (s + P['sm1']))
        qa_c = quot(Kc, P['xa'])
        Qad = acb_poly(dco(qa_c))
        Q2 = acb_poly(quot(qa_c, P['xa']))

        def dda(s, xx, t):
            sa = P['sa']
            D2 = peval(P['Qa'], xx)
            dD2 = peval(Qad, xx) * (-t / (2 * R * s)) + peval(Q2, xx) * (-1 / (2 * R * sa))
            ds = -t / (2 * s) - 1 / (2 * sa)
            return -dD2 / (R * (s + sa)) + D2 * ds / (R * (s + sa) * (s + sa))
        dxm1 = ddx(P['sPp'], P['xPp'])
        dxm1m = ddx(P['sPm'], P['xPm'])
        daw = dda(P['saw'], P['xaw'], w)
        day = dda(P['say'], P['xay'], y)
        qd = d * (q * rd / rho - 1)
        g3 = (P['KdPp'] * ev + q * E * jm1p - 2 * q * E * E * (w - 1) * dxm1 + qd * P['DKaw']
              + q * d * jaw + a * d * daw)
        g4 = (P['KdPm'] * bv + q * Bv * jm1m + 2 * q * Bv * Bv * dxm1m - qd * (y - 1) * P['DKay']
              - q * d * (y - 1) * jay - a * d * (y - 1) * day)
        g5 = peval(acb_poly(jc), P['xh']) + P['Kdh'] * Hv - rd * P['Kv'] - rho * jv
        xb, sb = P['xb'], P['sb']
        dxi = -1 / (2 * R * sb)
        ddxi = -1 / (4 * R * (1 - be) * sb)
        Kp = P['Kp']
        hp = acb_poly(dco(P['hc']))(xb) * dxi
        Kpp = acb_poly(dco(dco(Kc)))(xb) * dxi * dxi + acb_poly(dco(Kc))(xb) * ddxi
        Kpa = -acb_poly(dco(Kc))(P['xa']) / (2 * R * P['sa'])
        s6 = acb_poly(Hc)(xb) + (hp - 1) * bd
        s7 = acb_poly(dco(jc))(xb) * dxi + Kpp * bd
        s8 = (acb_poly(jc)(P['xm1']) - a * d * acb_poly(jc)(P['xa']) - a * d * rd / rho * Kp(P['xa'])
              - d * Kpa)
        return [g1, g2, g3, g4, g5], [s6, s7, s8]

    def coef_residual(self, rows, scal):
        out = []
        for f in rows:
            out += coefs_of(f, self.n)
        return out + list(scal)
