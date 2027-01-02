"""Torus pass (K2, K3, K6, K10; zeroth orders for the majorants).

usage: torus.py shape.npy spec.npy n Nz Nx k0 k1 out.jsonl [prec]

Cells: z-arcs centred at z_k = 1.001 exp(2 pi i k/Nz), half-angle hz = pi/Nz, times xi-arcs centred at
xi_m = exp(2 pi i m/Nx), half-angle hx = pi/Nx.  Enclosures (all Arb):
 * own-disk value of a predictor function f on a cell:
     f(z_k, xi_m) + disk(hz |z f_z| + hx |xi f_xi| + R2tot_f),  R2tot_f = (1/2) sum_{a,j} |c_aj| 1.001^a (a hz + j hx)^2,
   the three point values by exact node powers and acb.dft (|e^{ix}-1-ix| <= x^2/2 in both angles);
 * spatial coefficient f_j(z) on the arc: f_j(z_k) + disk(r_j), r_j = hz |z f_j'(z_k)| + (hz^2/2) sum_a a^2 |c_aj| 1.001^a;
 * composition p(z,u), u in a ball U = u0 + disk(rho_U):
     p_k(u0) + disk( rho_U * sum_j j |c_j| R^(j-1) + sum_j r_j R^j ),  R = |u0| + rho_U,
   (mean value along the segment, plus the arc variation of the coefficients); real sums, no wrapping;
 * Blaschke moduli |B(u)| as products over the distinct zeros of |b_gamma(u)|^mult (real arithmetic).
Per z-arc it records sup/inf of every quantity of K2/K3, the K6 bounds for both inner factors and both
derivatives, and winding data.  One JSON line per arc; upper bounds rounded up, lower bounds down.
"""
import sys, json, time, math
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import numpy as np
from flint import acb, arb, acb_poly, arb_poly, fmpq, fmpz, ctx
import mp
from pred import Pred, node_weights, eval_at_nodes, eval_values_and_derivs
from basis import VTAB, KTAB


def fup(x):
    v = float(x.upper().mid()) if isinstance(x, arb) else float(x)
    return math.nextafter(math.nextafter(v, math.inf), math.inf) if math.isfinite(v) else math.inf   # nan -> +inf


def fdn(x):
    v = float(x.lower().mid()) if isinstance(x, arb) else float(x)
    return math.nextafter(math.nextafter(v, -math.inf), -math.inf) if math.isfinite(v) else -math.inf   # nan -> -inf


def ub(x):
    return x.abs_upper().upper()


def lb(x):
    return x.abs_lower().lower()


def disk(c, r):
    """acb ball containing the disk with centre c (acb) and radius r (arb >= 0)."""
    return c + acb(arb(0, r), arb(0, r))


def ball_json(v):
    re_, im_ = float(v.real.mid()), float(v.imag.mid())
    err = (v.real - re_).abs_upper() + (v.imag - im_).abs_upper()
    return [re_, im_, fup(err)]


def distinct(tab, which):
    """distinct zeros (exact decimal centres of A3 section 4) with their P or J multiplicities."""
    out = []
    for re_, im_, mP, mJ in tab:
        m = mP if which == 'P' else mJ
        if m == 0:
            continue
        g = acb(arb(re_), arb(im_))
        out.append((g, m))
        if im_ != 0:
            out.append((g.conjugate(), m))
    return out


ZD = {('V', w): distinct(VTAB, w) for w in 'PJ'}
ZD.update({('K', w): distinct(KTAB, w) for w in 'PJ'})


def absB(u, slot, which):
    p = arb(1)
    for g, m in ZD[(slot, which)]:
        num = (u - g).abs_upper().upper()
        den = (1 - g.conjugate() * u).abs_lower().lower()
        if not (den > 0):
            return arb('inf')
        p = p * (num / den) ** m
    return p.upper()


def absBd(u, slot, which):
    s = arb(0)
    for g, m in ZD[(slot, which)]:
        lo = (u - g).abs_lower().lower()
        den = (1 - g.conjugate() * u).abs_lower().lower()
        if not (lo > 0 and den > 0):
            return arb('inf')
        s += m * (1 - g.abs_lower() ** 2).upper() / (lo * den)
    return (absB(u, slot, which) * s).upper()


def mcost(u, slot, which):
    au = ub(u)
    if not (au < 1):
        return arb('inf')
    return (absB(u, slot, which) / (1 - au * au).sqrt()).upper()


def mdcost(u, slot, which):
    au = ub(u)
    if not (au < 1):
        return arb('inf')
    s = 1 - au * au
    return (absBd(u, slot, which) / s.sqrt() + absB(u, slot, which) * (1 + au * au).sqrt() / (s * s.sqrt())).upper()


def evnorm(u, slot, which='P'):
    """upper bound of the norm of the evaluation vector (phi_i(u))_i over the model space of B_P (or B_J):
    sum_i (1-|g_i|^2)/|1-conj(g_i) u|^2 prod_{j<i} |b_j(u)|^2 (= (1-|B|^2)/(1-|u|^2)), any |u| < 1/max|g|;
    grouped by distinct zeros (the sum is independent of the order)."""
    tot = arb(0)
    pre = arb(1)
    for g, m in ZD[(slot, which)]:
        den = (1 - g.conjugate() * u).abs_lower().lower()
        if not (den > 0):
            return arb('inf')
        num = (u - g).abs_upper().upper()
        c = (1 - g.abs_lower() ** 2).upper() / (den * den)
        bb = (num / den) ** 2
        for _ in range(m):
            tot += c * pre
            pre = pre * bb
    return tot.sqrt().upper()


def evdnorm(u, slot):
    """norm of the derivative-evaluation vector, |u| < 1: <= sqrt((1+|u|^2)/(1-|u|^2)^3) (A1 section 07)."""
    au = ub(u)
    if not (au < 1):
        return arb('inf')
    s = 1 - au * au
    return ((1 + au * au) / (s * s * s)).sqrt().upper()


class Poly:
    """polynomial in xi: coefficient centres (acb at the node) and arc radii r_j (arb)."""

    def __init__(self, cen, rad):
        # exact midpoints for Horner (their computation radii are moved into rad, so wrapping cannot amplify them)
        mids = [acb(c.real.mid(), c.imag.mid()) for c in cen]
        rad = [(arb(r) + (c - mc).abs_upper()).upper() for c, mc, r in zip(cen, mids, rad)]
        self.cen, self.rad = mids, rad
        self.cball = list(cen)          # original balls (node values at the node itself)
        self.p = acb_poly(mids)
        self.d1 = arb_poly([ub(cen[j]) * j for j in range(1, len(cen))] or [arb(0)])
        self.absc = arb_poly([ub(c) for c in mids])
        self._cache = {}
        self.r0 = arb_poly(rad)

    def at(self, U):
        u0 = acb(U.real.mid(), U.imag.mid())
        rU = (U - u0).abs_upper().upper()
        R = (u0.abs_upper() + rU).upper()
        key = int(math.ceil(float(R.upper().mid()) * 4096 * (1 + 1e-12))) + 1     # R' >= R on a 2^-12 grid
        c = self._cache.get(key)
        if c is None:
            Rg = arb(fmpq(key, 4096))
            c = (self.d1(Rg).upper(), self.r0(Rg).upper(), self.absc(Rg).upper())
            self._cache[key] = c
        e = rU * c[0] + c[1]
        # Horner at the exact centre in midpoint arithmetic with the a-posteriori rounding bound (mp.horner_gamma)
        v = self.p(u0)
        v = acb(v.real.mid(), v.imag.mid())
        e = e + mp.horner_gamma(len(self.cen)) * c[2]
        return disk(v, e.upper())

    def deriv(self):
        return Poly([self.cen[j] * j for j in range(1, len(self.cen))], [self.rad[j] * j for j in range(1, len(self.rad))])


def polyarc(coefs, k, Nz, hz, radius=None):
    """enclosure of the exact real polynomial sum c_a z^a on the z-arc around z_k = 1.001 exp(2 pi i k/Nz):
    value at z_k (direct powers, no Horner), plus hz |z f'(z_k)| + (hz^2/2) sum a^2 |c_a| 1.001^a."""
    r = arb(radius if radius is not None else fmpq(1001, 1000))
    v, dv, s2 = acb(0), acb(0), arb(0)
    rp = arb(1)
    for a, cq in enumerate(coefs):
        cz = acb(arb(fmpq((2 * k * a) % (2 * Nz), Nz))).exp_pi_i() * rp
        c = arb(cq)
        v += c * cz
        dv += (c * a) * cz
        s2 += abs(c) * a * a * rp
        rp = rp * r
    return disk(v, (ub(dv) * hz + s2 * hz * hz / 2).upper())


def dco(c):
    return [c[j] * j for j in range(1, len(c))]


class Stats:
    def __init__(self):
        self.mx, self.mn = {}, {}

    def hi(self, k, v):
        v = v.upper()
        self.mx[k] = v if k not in self.mx else self.mx[k].max(v)

    def lo(self, k, v):
        v = v.lower()
        self.mn[k] = v if k not in self.mn else self.mn[k].min(v)

    def absb(self, k, x):
        self.hi(k + '_max', x.abs_upper())
        self.lo(k + '_min', x.abs_lower())

    def dump(self):
        d = {k: fup(v) for k, v in self.mx.items()}
        d.update({k: fdn(v) for k, v in self.mn.items()})
        return d


def main():
    shp, spc, n, Nz, Nx, k0, k1, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    opts = dict(a.split('=') for a in sys.argv[9:] if '=' in a)
    ctx.prec = int(opts.get('prec', 96))
    rzq = fmpq(*map(int, opts.get('rz', '1001/1000').split('/')))
    rxq = fmpq(*map(int, opts.get('rx', '1/1').split('/')))
    ENV = opts.get('env', '0') == '1'      # K7-H: row envelopes of U P and T P on an enlarged torus
    RES = opts.get('res', '0') == '1'      # K8: outer bounds of the rows of F and rho G on an enlarged torus
    RESNEG = opts.get('resneg', '0') == '1'
    rzf, rxf = float(rzq.p) / float(rzq.q), float(rxq.p) / float(rxq.q)
    t0 = time.time()
    PX, PZ = Pred(shp), Pred(spc)
    hz = arb(fmpq(1, Nz)) * arb.pi() * (1 + arb(fmpq(1, 10 ** 9)))
    hx = arb(fmpq(1, Nx)) * arb.pi() * (1 + arb(fmpq(1, 10 ** 9)))
    out = open(outp, 'w')
    out.write(json.dumps({'params': dict(n=n, Nz=Nz, Nx=Nx, k0=k0, k1=k1, prec=ctx.prec, shape=shp, spec=spc,
                                         rz=str(rzq), rx=str(rxq), env=ENV, res=RES,
                                         nodevals=opts.get('nvx'), nvstep=opts.get('nvstep'), nvoff=opts.get('nvoff'))}) + '\n')
    S = {}
    for nm, P in (('X', PX), ('Z', PZ)):
        a_ = np.arange(P.Kz, dtype=float)
        wa0 = np.exp(a_ * math.log(rzf)) * (1 + 1e-12)
        S[nm + '0'] = P.abs_sums_all(wa0)
        S[nm + '1'] = P.abs_sums_all(wa0 * a_)
        S[nm + '2'] = P.abs_sums_all(wa0 * a_ * a_)

    def R2tot(nm, blk):
        if blk >= 5:
            return (arb(S[nm + '2'][5 * n + blk - 5]) * hz * hz / 2).upper()
        tot = arb(0)
        rxj = arb(1)
        for j in range(n):
            i = blk * n + j
            tot += rxj * (hz * hz * arb(S[nm + '2'][i]) + 2 * hz * hx * j * arb(S[nm + '1'][i]) + hx * hx * j * j * arb(S[nm + '0'][i])) / 2
            rxj = rxj * arb(rxq)
        return tot.upper()
    R2T = {(nm, b): R2tot(nm, b) for nm in 'XZ' for b in range(8)}
    ks = list(range(k0, k1))
    allX, allZ = list(range(PX.nser)), list(range(PZ.nser))
    if 'nvx' in opts:       # precomputed node values of the grid (nodevals.py): no predictor evaluation here
        from nodevals import NodeVals
        st_, off_ = int(opts.get('nvstep', 1)), int(opts.get('nvoff', 0))
        nX, nZ = NodeVals(opts['nvx'], off_, st_), NodeVals(opts['nvz'], off_, st_)
        CX, DX = nX.get(ks, allX, 0), nX.get(ks, allX, 1)
        CZ, DZ = nZ.get(ks, allZ, 0), nZ.get(ks, allZ, 1)
    else:
        CX, DX = eval_values_and_derivs(PX, ks, Nz, allX, radius=rzq)
        CZ, DZ = eval_values_and_derivs(PZ, ks, Nz, allZ, radius=rzq)
    out.write(json.dumps({'note': f'nodes evaluated {time.time() - t0:.1f}s'}) + '\n')
    c_, C_, lR_, lr_ = [mp.poly_q(rw) for rw in mp.FRAME_Q]
    Ap = mp.poly_q(mp.A_Q)
    rad = arb(rzq)
    rx = arb(rxq)
    xic = [acb(arb(fmpq(2 * m, Nx))).exp_pi_i() * rx for m in range(Nx)]
    xib = [disk(x, (rx * hx).upper()) for x in xic]
    rxp = [arb(1)]
    for j in range(1, n):
        rxp.append(rxp[-1] * rx)
    s2 = acb(arb(2).sqrt())
    names = ['V', 'E', 'h', 'B', 'K']
    snames = ['v', 'e', 'H', 'b', 'j']
    for r, k in enumerate(ks):
        st = Stats()
        zc = acb(rad) * acb(arb(fmpq(2 * k, Nz))).exp_pi_i()
        a = polyarc(mp.A_Q, k, Nz, hz, rzq)
        c, C, lR, lr = [polyarc(rw, k, Nz, hz, rzq) for rw in mp.FRAME_Q]
        rr, R = lr.exp(), lR.exp()
        q = a * a
        polys, own = {}, {}
        for nm, Cn, Dn, lab in (('X', CX[r], DX[r], names), ('Z', CZ[r], DZ[r], snames)):
            for b in range(5):
                cen = Cn[b * n:(b + 1) * n]
                rd = [(ub(Dn[b * n + j]) * hz + arb(S[nm + '2'][b * n + j]) * hz * hz / 2).upper() for j in range(n)]
                polys[lab[b]] = Poly(cen, rd)
                vals = mp.vals_of([cen[j] * rxp[j] for j in range(n)], Nx).x
                zv = mp.vals_of([Dn[b * n + j] * rxp[j] for j in range(n)], Nx).x
                xv = mp.vals_of([cen[j] * j * rxp[j] for j in range(n)], Nx).x
                R2b = R2T[(nm, b)]
                own[lab[b]] = [disk(vals[m], (ub(zv[m]) * hz + ub(xv[m]) * hx + R2b).upper()) for m in range(Nx)]
        scal = {}
        for nm, Cn, Dn, lab in (('X', CX[r], DX[r], ['beta', 'd', 'rho']), ('Z', CZ[r], DZ[r], ['bdot', 'rdot', 'ell'])):
            for t in range(3):
                i = 5 * n + t
                scal[lab[t]] = disk(Cn[i], (ub(Dn[i]) * hz + R2T[(nm, 5 + t)]).upper())
        PV, PK, Ph, PB = polys['V'], polys['K'], polys['h'], polys['B']
        PdV, PdK = PV.deriv(), PK.deriv()
        be, d, rho, ell = scal['beta'], scal['d'], scal['rho'], scal['ell']
        for nm in ('beta', 'd', 'rho', 'ell', 'bdot', 'rdot'):
            st.absb(nm, scal[nm])
        for nm, v in (('a', a), ('r', rr), ('R', R)):
            st.absb(nm, v)
        st.hi('abs_1mC_over_r', ((1 - C) / rr).abs_upper())
        st.lo('Re_c_minus_absR', c.real - R.abs_upper())
        xm1 = (s2 - c) / R
        sa = (1 - a).sqrt(); xa = (sa - c) / R
        sb = (1 - be).sqrt(); xb = (sb - c) / R
        st.lo('Re_rad_1ma', (1 - a).real); st.lo('Re_rad_1mbeta', (1 - be).real)
        for nm, u in (('xm1', xm1), ('xa', xa), ('xb', xb)):
            st.hi('abs_' + nm, u.abs_upper())
        st.absb('Kp_m1', -PdK.at(xm1) / (2 * R * s2))
        st.absb('Kp_a', -PdK.at(xa) / (2 * R * sa))
        ad = ub(a * d)
        dxi_b = ub(1 / (2 * R * sb))
        ends = {}
        for tag in 'PJ':
            km1, ka = mcost(xm1, 'K', tag), mcost(xa, 'K', tag)
            ends[tag] = dict(km1=km1, ka=ka, jp=(mdcost(xb, 'K', tag) * dxi_b).upper(), jK=(km1 + ad * ka).upper())
        lam_of = {0: acb(1), 1: ell}
        nu_of = {0: acb(1), 1: q}
        acc = {(t, sp): [arb(0), arb(0), arb(0)] for t in 'PJ' for sp in (0, 1)}
        envacc = {sp: {rw: arb(0) for rw in 'veHbj'} for sp in (0, 1)}
        if RES:
            resacc = {'F': [arb(0)] * 5, 'G': [arb(0)] * 5}
            Pv, Pj, PH = polys['v'], polys['j'], polys['H']
            Km1b, Kab = PK.at(xm1), PK.at(xa)
            jm1b, jab = Pj.at(xm1), Pj.at(xa)
            Kpab = -PdK.at(xa) / (2 * R * sa)
            Km1 = Km1b.abs_upper().upper(); Ka = Kab.abs_upper().upper()
            jm1 = jm1b.abs_upper().upper(); ja = jab.abs_upper().upper()
            Kpa = Kpab.abs_upper().upper()
            bd, rdt = scal['bdot'], scal['rdot']
            aq_, aa_, ad_ = lb(q), lb(a), ub(a * d)
            arho = lb(rho)
            qd_ = ub(d) * (ub(q) * ub(rdt) / arho + 1)
        if ENV:
            nKm1, nKa = evnorm(xm1, 'K'), evnorm(xa, 'K')
            Kam = PK.at(xa).abs_upper().upper()
        for m in range(Nx):
            xi = xib[m]
            w = C + rr * xi
            cy = c + R * xi
            y = 1 - cy * cy
            E, Vv, h, B = own['E'][m], own['V'][m], own['h'][m], own['B'][m]
            for t in names + snames:
                st.absb(t, own[t][m])
            st.absb('Kxi', PdK.at(xi))
            st.hi('abs_w', w.abs_upper()); st.hi('abs_y', y.abs_upper())
            st.lo('abs_w_minus_1', (w - 1).abs_lower())
            Pp = 1 + q * (w - 1) * E
            Pm = 1 - q * B
            uPp, uPm = (Pp - C) / rr, (Pm - C) / rr
            st.hi('abs_uPp', uPp.abs_upper()); st.hi('abs_uPm', uPm.abs_upper())
            rts = {}
            for nm, v in (('1pPp', 1 + Pp), ('1pPm', 1 + Pm), ('1maw', 1 - a * w), ('1may', 1 - a * y), ('1mh', 1 - h)):
                st.lo('Re_rad_' + nm, v.real)
                sq = v.sqrt()
                rts[nm] = (sq, (sq - c) / R)
                st.hi('abs_x' + nm, rts[nm][1].abs_upper())
            sPp, xPp = rts['1pPp']; sPm, xPm = rts['1pPm']; sh, xh = rts['1mh']
            VPp, VPm = PV.at(uPp), PV.at(uPm)
            dVPp, dVPm = PdV.at(uPp) / rr, PdV.at(uPm) / rr
            KdPp = -PdK.at(xPp) / (2 * R * sPp)
            KdPm = -PdK.at(xPm) / (2 * R * sPm)
            Kdh = -PdK.at(xh) / (2 * R * sh)
            me = Vv - q * (w - 1) * dVPp
            mb = 1 + q * h * h * dVPm
            for nm, v in (('VPp', VPp), ('VPm', VPm), ('KdPp', KdPp), ('KdPm', KdPm), ('Kdh', Kdh), ('me', me), ('mb', mb)):
                st.absb(nm, v)
            if RES:
                # rows of F and rho G as ball expressions on the cell (differences before division, the identities
                # 1 - P+ = -q(w-1)E, 1 - P- = qB, aw - a = a(w-1), ay - a = a(y-1)); holomorphic rows, maximum principle
                xaw_, xay_ = rts['1maw'][1], rts['1may'][1]
                saw_, say_ = rts['1maw'][0], rts['1may'][0]
                KxPp, KxPm = PK.at(xPp), PK.at(xPm)
                Kaw_, Kay_ = PK.at(xaw_), PK.at(xay_)
                Kh_ = PK.at(xh)
                e_o, v_o, H_o, b_o, j_o, K_o = (own[t][m] for t in ('e', 'v', 'H', 'b', 'j', 'K'))
                qw1 = q * (w - 1)
                f1 = E * Vv - VPp
                f2 = B - h * h * VPm
                f3 = -(KxPp - Km1b) / qw1 + d * (Kaw_ - Kab) / (a * (w - 1))
                f4 = (KxPm - Km1b) / q - d * (Kay_ - Kab) / a
                f5 = Kh_ - rho * K_o
                KpX, KpXm = KdPp, KdPm
                Kpaw = -PdK.at(xaw_) / (2 * R * saw_)
                Kpay = -PdK.at(xay_) / (2 * R * say_)
                jxPp, jxPm, jaw_v, jay_v, jh_v = Pj.at(xPp), Pj.at(xPm), Pj.at(xaw_), Pj.at(xay_), Pj.at(xh)
                qd = d * (q * rdt / rho - 1)
                Ejm1p = -(jxPp - jm1b) / qw1
                E2dx = -E * KpX / q - (KxPp - Km1b) / (q * qw1)
                DKaw_ = (Kaw_ - Kab) / (a * (w - 1))
                jaw_ = (jaw_v - jab) / (a * (w - 1))
                daw_ = (w * Kpaw - Kpab) / (a * (w - 1)) - (Kaw_ - Kab) / (a * a * (w - 1))
                g1 = e_o * Vv + ell * E * v_o - q * Pv.at(uPp) - q * dVPp * (w - 1) * (2 * E + e_o)
                g2 = b_o - 2 * ell * h * VPm * H_o - q * h * h * Pv.at(uPm) + q * h * h * dVPm * (2 * B + b_o)
                g3 = KpX * e_o + q * Ejm1p - 2 * q * E2dx + qd * DKaw_ + q * d * jaw_ + a * d * daw_
                Bjm1m = (jxPm - jm1b) / q
                B2dx = (KpXm * q * B - (KxPm - Km1b)) / (q * q)
                yDKay = (Kay_ - Kab) / a
                yjay = (jay_v - jab) / a
                yday = (y * Kpay - Kpab) / a - (Kay_ - Kab) / (a * a)
                g4 = KpXm * b_o + q * Bjm1m + 2 * q * B2dx - qd * yDKay - q * d * yjay - a * d * yday
                g5 = jh_v + Kdh * H_o - rdt * K_o - rho * j_o
                if RESNEG:                           # negative control: a wrong row (row 1 of F off by 1e17 > 1e16)
                    f1 = f1 + acb(arb(10) ** 17)
                for i, v in enumerate((f1, f2, f3, f4, f5)):
                    resacc['F'][i] = resacc['F'][i].max(ub(v))
                for i, v in enumerate((g1, g2, g3, g4, g5)):
                    resacc['G'][i] = resacc['G'][i].max(ub(rho * v))
                continue
            if ENV:
                nVp, nVm = evnorm(uPp, 'V'), evnorm(uPm, 'V')
                nK = {nm: evnorm(rts[nm][1], 'K') for nm in rts}
                Kaw = PK.at(rts['1maw'][1]).abs_upper().upper(); Kay = PK.at(rts['1may'][1]).abs_upper().upper()
                aa, aw1 = lb(a), lb(w - 1)
                for sp in (0, 1):
                    lam, nu = lam_of[sp], nu_of[sp]
                    anu, aq = ub(nu), lb(q)
                    r1 = anu * nVp
                    r2 = ub(nu * h * h) * nVm
                    r3 = anu / aq * (nK['1pPp'] + nKm1 + ad * (nK['1maw'] + nKa)) / aw1
                    r4 = anu / aq * (nK['1pPm'] + nKm1 + ad * (nK['1may'] + nKa))
                    r5 = nK['1mh']
                    DKaw_b = (Kaw + Kam) / (aa * aw1)          # |[K]_a(aw)|
                    DKay_b = (Kay + Kam) / aa                  # |(y-1)[K]_a(ay)|
                    if sp == 0:
                        c1 = c2 = arb(0); c3, c4 = DKaw_b, DKay_b
                    else:
                        fq = ub(q * d / rho)
                        c1 = ub(E * own['v'][m]); c2 = ub(2 * h * VPm * own['H'][m]); c3, c4 = fq * DKaw_b, fq * DKay_b
                    c5 = ub(own['K'][m])
                    e_ = (r3 + c3) / lb(KdPp)
                    b_ = (r4 + c4) / lb(KdPm)
                    v_ = (r1 + c1 + ub(me) * e_) / lb(lam * E)
                    H_ = (r2 + c2 + ub(mb) * b_) / lb(2 * lam * h * VPm)
                    j_ = (r5 + c5 + ub(Kdh) * H_) / lb(rho)
                    for rw, val in zip('veHbj', (v_, e_, H_, b_, j_)):
                        envacc[sp][rw] = envacc[sp][rw].max(val.upper())
                continue
            # ||M^{-1}||_inf: maximum absolute row sum of the pointwise triangular inverse (order e, b, v, H, j)
            for sp in (0, 1):
                lam = lam_of[sp]
                re_ = 1 / lb(KdPp)
                rb_ = 1 / lb(KdPm)
                rv_ = (1 + ub(me) * re_) / lb(lam * E)
                rH_ = (1 + ub(mb) * rb_) / lb(2 * lam * h * VPm)
                rj_ = (1 + ub(Kdh) * rH_) / lb(rho)
                st.hi(f'Minv_{sp}', re_.max(rb_).max(rv_).max(rH_).max(rj_))
            for tag in 'PJ':
                mVp, mVm = mcost(uPp, 'V', tag), mcost(uPm, 'V', tag)
                mK = {nm: mcost(rts[nm][1], 'K', tag) for nm in rts}
                en = ends[tag]
                for sp in (0, 1):
                    lam, nu = lam_of[sp], nu_of[sp]
                    anu, aq = ub(nu), lb(q)
                    estar = anu / aq * (mK['1pPp'] + en['km1'] + ad * (mK['1maw'] + en['ka'])) / (lb(w - 1) * lb(KdPp))
                    bstar = anu / aq * (mK['1pPm'] + en['km1'] + ad * (mK['1may'] + en['ka'])) / lb(KdPm)
                    vstar = (anu * mVp + ub(me) * estar) / lb(lam * E)
                    Hstar = (ub(nu * h * h) * mVm + ub(mb) * bstar) / lb(2 * lam * h * VPm)
                    jstar = (ub(Kdh) * Hstar + mK['1mh']) / lb(rho)
                    A_ = acc[(tag, sp)]
                    A_[0] += (vstar * vstar).upper()
                    A_[1] += (jstar * jstar).upper()
                    A_[2] = A_[2].max(vstar.upper()).max(estar.upper()).max(bstar.upper()).max(Hstar.upper()).max(jstar.upper())
        hB, BB = Ph.at(xb), PB.at(xb)
        PmB = 1 - q * BB
        uPmB = (PmB - C) / rr
        sPmB = (1 + PmB).sqrt(); xPmB = (sPmB - c) / R
        sayB = (1 - a * be).sqrt(); xayB = (sayB - c) / R
        KdPmB = -PdK.at(xPmB) / (2 * R * sPmB)
        VPmB = PV.at(uPmB); dVPmB = PdV.at(uPmB) / rr
        st.absb('hB', hB); st.absb('BB', BB); st.absb('KdPmB', KdPmB); st.absb('VPmB', VPmB)
        st.hi('abs_uPmB', uPmB.abs_upper()); st.hi('abs_xPmB', xPmB.abs_upper()); st.hi('abs_xayB', xayB.abs_upper())
        st.lo('Re_rad_1pPmB', (1 + PmB).real); st.lo('Re_rad_1mayB', (1 - a * be).real)
        st.absb('mbB', 1 + q * hB * hB * dVPmB)
        rec = {'k': k}
        if RES:
            dxi = -1 / (2 * R * sb)
            ddxi_ = -1 / (4 * R * (1 - be) * sb)
            Kpp_ = PdK.deriv().at(xb) * dxi * dxi + PdK.at(xb) * ddxi_
            hp_ = Ph.deriv().at(xb) * dxi
            F6 = Ph.at(xb) - be
            F7 = PdK.at(xb) * dxi - 1
            F8 = Km1b - a * d * Kab
            G6 = PH.at(xb) + (hp_ - 1) * bd
            G7 = Pj.deriv().at(xb) * dxi + Kpp_ * bd
            G8 = jm1b - a * d * jab - a * d * rdt / rho * Kab - d * Kpab
            rec['resF_rows'] = [fup(v) for v in resacc['F']]
            rec['resF_scal'] = [fup(ub(v)) for v in (F6, F7, F8)]
            rec['resG_rows'] = [fup(v) for v in resacc['G']]
            rec['resG_scal'] = [fup(ub(rho * v)) for v in (G6, G7, G8)]
        if ENV:
            ddxi = 1 / (4 * R * (1 - be) * sb)
            Kpp_b = (PdK.deriv().at(xb).abs_upper() * dxi_b * dxi_b + PdK.at(xb).abs_upper() * ub(ddxi)).upper()
            hp_b = (Ph.deriv().at(xb).abs_upper() * dxi_b).upper()
            nVmB = evnorm(uPmB, 'V')
            Hp_ = polys['H']
            KayB = PK.at(xayB).abs_upper().upper()
            for sp in (0, 1):
                lam, nu = lam_of[sp], nu_of[sp]
                r2B = ub(nu * hB * hB) * nVmB
                r4B = ub(nu) / lb(q) * (evnorm(xPmB, 'K') + nKm1 + ad * (evnorm(xayB, 'K') + nKa))
                c4B = (KayB + Kam) / lb(a) * (ub(q * d / rho) if sp else 1)
                c2B = ub(2 * hB * VPmB * Hp_.at(xb)) if sp else arb(0)
                bB = (r4B + c4B) / lb(KdPmB)
                HB = (r2B + c2B + ub(1 + q * hB * hB * dVPmB) * bB) / lb(2 * lam * hB * VPmB)
                sc1 = HB + hp_b + 2
                sc2 = evdnorm(xb, 'K') * dxi_b + Kpp_b + 1
                sc3 = nKm1 + ad * nKa + ub(a) * Kam * (ub(d / rho) if sp else 1) + 1
                ev = envacc[sp]
                rec[f'env{sp}_rows'] = {rw: fup(ev[rw]) for rw in 'veHbj'}
                rec[f'env{sp}_scal'] = [fup(sc1), fup(sc2), fup(sc3)]
                rec[f'env{sp}_TPHS'] = fup((ev['v'] ** 2 + ev['j'] ** 2 + sc1 ** 2 + sc2 ** 2 + sc3 ** 2).sqrt())
        for tag in ('PJ' if not (ENV or RES) else ''):
            en = ends[tag]
            for sp in (0, 1):
                lam, nu = lam_of[sp], nu_of[sp]
                bst = ub(nu) / lb(q) * (mcost(xPmB, 'K', tag) + en['km1'] + ad * (mcost(xayB, 'K', tag) + en['ka'])) / lb(KdPmB)
                Hb = (ub(nu * hB * hB) * mcost(uPmB, 'V', tag) + ub(1 + q * hB * hB * dVPmB) * bst) / lb(2 * lam * hB * VPmB)
                A_ = acc[(tag, sp)]
                T2 = A_[0] / Nx + A_[1] / Nx + Hb * Hb + en['jp'] * en['jp'] + en['jK'] * en['jK']
                rec[f'TQ_{tag}{sp}'] = fup(T2.sqrt())
                rec[f'UQ_{tag}{sp}'] = fup(A_[2].max(Hb.upper()))
        rec.update(st.dump())
        one = acb(rx)
        nodev = {'E': polys['E'].at(one), 'V': polys['V'].at(one), 'h': polys['h'].at(one), 'Kxi': PdK.at(one)}
        # z-winding cells (31 Dec 22:30): the enclosure of f(., xi = rx) over the z-arc (xi exact), not the (z, xi) cell;
        # the xi width of the cell is not needed for the winding in z at xi = rx and made the K_xi chords fail
        cellv = {'E': polys['E'].at(one), 'V': polys['V'].at(one), 'h': polys['h'].at(one), 'Kxi': PdK.at(one)}
        rec['wn'] = {t: ball_json(v) for t, v in nodev.items()}
        rec['wc'] = {t: ball_json(v) for t, v in cellv.items()}
        X = CX[r]
        sn = {'rho': X[5 * n + 2], 'd': X[5 * n + 1], 'ell': CZ[r][5 * n + 2], 'A': polyarc(mp.A_Q, k, Nz, arb(0), rzq)}
        rec['wsn'] = {t: ball_json(v) for t, v in sn.items()}
        rec['wsc'] = {t: ball_json(v) for t, v in (('rho', rho), ('d', d), ('ell', ell), ('A', a))}
        if k == 0:
            pts = {'E': polys['E'].cball, 'V': polys['V'].cball, 'h': polys['h'].cball,
                   'Kxi': [polys['K'].cball[j] * j for j in range(1, len(polys['K'].cball))]}
            rec['xi_nodes'] = {t: [ball_json(v) for v in mp.vals_of([cf[j] * rxp[j] for j in range(len(cf))], Nx).x] for t, cf in pts.items()}
            rec['xi_cells'] = {'E': [ball_json(v) for v in own['E']], 'V': [ball_json(v) for v in own['V']],
                               'h': [ball_json(v) for v in own['h']], 'Kxi': [ball_json(PdK.at(x)) for x in xib]}
        out.write(json.dumps(rec) + '\n')
        out.flush()
    out.write(json.dumps({'note': f'done {time.time() - t0:.1f}s'}) + '\n')


if __name__ == '__main__':
    main()
