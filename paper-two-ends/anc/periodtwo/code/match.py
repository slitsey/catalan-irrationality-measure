"""K5 (A1 §§04, 09, H5): matching of the global predictor with the paper's local solution at z_c, A(z_c) = a_c.

usage: match.py shape.npy spec.npy n tip-series.txt spec-series.txt out.json [N]

Local data (Hexagon 2612.05228, pr:localfold): predictor row 0 of tip-series.txt (680 Taylor coefficients per
function in the normalized local variables (w - c+)/r+, (y - c-)/r-, order V, E (= D, P+ = 1 + (w-1)E), sigma,
P-, K, then beta, tau, rho); the paper's solution is within 1e-32 of it in the sum norm (so in sup on the closed
unit discs), and its spectral solution within 2e-15 of row 0 of spec-series.txt (eigenvalue zeta last).
Charts: c+ = .831-.164i, r+ = .491; c- = -.293-.477i, r- = 1.221 (affine in y).
Every bound below includes the paper's errors.  Sup bounds of small differences use the paper's mesh lemma (4) on
N roots of the global spatial circle with the stated (D, N) and a jet-majorant tail; coarse bounds (inclusions, the
lower and upper bounds of A1 §09) use cell enclosures covering the circle and, for lower bounds on the whole disc,
a zero winding of the image curve.
"""
import sys, json, math, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
from flint import acb, arb, acb_poly, arb_poly, arb_mat, fmpq, ctx
import mp
from pred import Pred, eval_at_nodes
from torus import Poly, disk, ub, lb, fup, fdn
from mj import M, comp as mcomp, poly_jet_sum


def cdec(tok):
    re_, im_ = tok.split(',')
    return acb(arb(mp.dec(re_)), arb(mp.dec(im_)))


def read_rows(path):
    return [[cdec(t) for t in line.split()] for line in Path(path).read_text().split('\n') if line.strip()]


def weights_at(z, Kz):
    """real arb_mat rows (1 x Kz) of Re, Im of z^a, each power formed as exp(a log z) (no Horner)."""
    L = z.log()
    Wre, Wim = arb_mat(1, Kz), arb_mat(1, Kz)
    for a in range(Kz):
        p = (L * a).exp()
        Wre[0, a] = p.real
        Wim[0, a] = p.imag
    return Wre, Wim


def main():
    shp, spc, n, tipf, specf, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
    N = int(sys.argv[7]) if len(sys.argv) > 7 else 16384
    t0 = time.time()
    ctx.prec = 512
    res = {'params': dict(shape=shp, spec=spc, n=n, N=N, prec=ctx.prec)}
    ok = True

    def chk(name, val, cond):
        nonlocal ok
        res[name] = val if isinstance(val, (bool, int)) else float(val.mid()) if isinstance(val, arb) else val
        res[name + '_ok'] = bool(cond)
        ok = ok and bool(cond)
    ac = acb(arb(mp.dec('.612446284766661')), arb(mp.dec('-.267121142507579')))
    cp = acb(arb(mp.dec('.831')), arb(mp.dec('-.164'))); rp_ = arb(mp.dec('.491'))
    cm = acb(arb(mp.dec('-.293')), arb(mp.dec('-.477'))); rm_ = arb(mp.dec('1.221'))
    # ---- z_c: Newton on the exact polynomial A, certified by a Rouche / linear-dominance test ----
    Ap = acb_poly([acb(arb(q)) for q in mp.A_Q])
    dA, ddA = Ap.derivative(), Ap.derivative().derivative()
    z = acb(0, arb(mp.dec('-.2473282'))).exp()
    for _ in range(12):
        z = z - (Ap(z) - ac) / dA(z)
        z = acb(z.real.mid(), z.imag.mid())
    rz = arb(10) ** (-45)
    zb = disk(z, rz)
    # A(zb) - a_c contains 0 uniquely: |A(z)-a_c| + sup|A''| r^2/2 < |A'(z)| r
    lhs = ub(Ap(z) - ac) + ub(ddA(zb)) * rz * rz / 2
    chk('zc_linear_dominance', fup(lhs) / fdn(lb(dA(z)) * rz), bool(lhs < lb(dA(z)) * rz))
    # Evaluate at the exact centre z_m (a ball argument would be amplified by the long Horner chains); the true
    # z_c is within rz = 1e-45 of it.  Every compared quantity is holomorphic in z on the collar |z - z_m| <= 5e-4
    # (|z_m| < 1.0005), with sup bounded by 1e4 there (torus envelopes: V < 8, E, h < 3, B < 15, K < 50 and the local
    # polynomials' norms 2.83, .709, 1.207, 1.048, 10.015 at radius 1.06), so by Cauchy each changes by at most
    # 1e4 * 1e-45 / (5e-4 - 1e-45) < 1e-37 between z_m and z_c.  EPSZ = 1e-36 is added to every small comparison.
    zc = z
    EPSZ = arb(10) ** (-36)
    chk('abs_zm_lt_1.0005', fup(z.abs_upper()), bool(z.abs_upper() < arb(fmpq(10005, 10000))))
    res['zc'] = [float(z.real.mid()), float(z.imag.mid())]
    # ---- global predictor at z_c ----
    PX, PZ = Pred(shp), Pred(spc)
    W = weights_at(zc, PX.Kz)
    X = eval_at_nodes(PX, *W, list(range(PX.nser)))[0]
    W = weights_at(zc, PZ.Kz)
    Zg = eval_at_nodes(PZ, *W, [5 * n + 2])[0]
    ellg = Zg[0]
    fr = mp.Frame(zc)
    a, Cg, rg, cg, Rg = fr.a, fr.C, fr.r, fr.c, fr.R
    q = a * a
    Vc, Ec, hc, Bc, Kc = [X[i * n:(i + 1) * n] for i in range(5)]
    be, dg, rhog = X[5 * n:5 * n + 3]
    # ---- local predictor (row 0) ----
    rows = read_rows(tipf)
    L0 = rows[0]
    nl = 680
    vl, el, sl, pl, kl = [L0[i * nl:(i + 1) * nl] for i in range(5)]
    bl, tl, rl = L0[5 * nl:5 * nl + 3]
    if len(sys.argv) > 8 and sys.argv[8] == 'neg':     # negative control: perturb the local tau by 1e-25
        tl = tl + arb(10) ** (-25)
        res['NEGATIVE_CONTROL'] = 'tau_l perturbed by 1e-25'
    srows = read_rows(specf)
    zeta_l = srows[0][-1]
    ERR, SERR = arb(10) ** (-32), 2 * arb(10) ** (-15)
    # ---- geometry at z_c (A1 §09) ----
    chk('pos_disc_in_local_995', fup(((Cg - cp).abs_upper() + rg.abs_upper()) / rp_), bool(((Cg - cp).abs_upper() + rg.abs_upper()) / rp_ < arb(fmpq(995, 1000))))
    chk('abs_q_in_(.4,.46)', fup(q.abs_upper()), bool(q.abs_lower() > arb(fmpq(4, 10)) and q.abs_upper() < arb(fmpq(46, 100))))
    chk('abs_r_gt_.4', fdn(lb(rg)), bool(lb(rg) > arb(fmpq(4, 10))))
    chk('abs_R_gt_.5', fdn(lb(Rg)), bool(lb(Rg) > arb(fmpq(5, 10))))
    chk('abs_ad_lt_.2', fup(ub(a * dg)), bool(ub(a * dg) < arb(fmpq(2, 10))))
    sbg = (1 - be).sqrt(); xbg = (sbg - cg) / Rg
    chk('beta_coord_lt_.92', fup(ub(xbg)), bool(ub(xbg) < arb(fmpq(92, 100))))
    # cells on the global spatial circle
    Nc = 4096
    hx = arb.pi() / Nc * (1 + arb(fmpq(1, 10 ** 9)))
    xis = [disk(acb(arb(fmpq(2 * m, Nc))).exp_pi_i(), hx) for m in range(Nc)]
    zero = [arb(0)] * 1000
    PV, PE, Ph, PB, PK = (Poly(c, zero[:len(c)]) for c in (Vc, Ec, hc, Bc, Kc))
    Pvl, Pel, Psl, Ppl, Pkl = (Poly(c, zero[:len(c)]) for c in (vl, el, sl, pl, kl))
    Pdkl, Pdvl = Pkl.deriv(), Pvl.deriv()
    Pddkl = Pdkl.deriv()
    st = {}

    def hi(k, v):
        v = v.upper(); st[k] = v if k not in st else st[k].max(v)

    def lo(k, v):
        v = v.lower(); st[k] = v if k not in st else st[k].min(v)
    s2 = acb(arb(2).sqrt())
    for xi in xis:
        w = Cg + rg * xi
        cy = cg + Rg * xi
        y = 1 - cy * cy
        E, V, h, B = PE.at(xi), PV.at(xi), Ph.at(xi), PB.at(xi)
        Pp = 1 + q * (w - 1) * E
        Pm = 1 - q * B
        uPp, uPm = (Pp - Cg) / rg, (Pm - Cg) / rg
        roots = {nm: ((1 - x).sqrt() - cg) / Rg for nm, x in (('mPp', -Pp), ('mPm', -Pm), ('aw', a * w), ('ay', a * y), ('h', h))}
        for nm, u in (('uPp', uPp), ('uPm', uPm), *roots.items()):
            hi('glob_abs_' + nm, u.abs_upper())
        lo('abs_w_minus_1', (w - 1).abs_lower())
        for nm, v in (('1pPp', 1 + Pp), ('1pPm', 1 + Pm), ('1maw', 1 - a * w), ('1may', 1 - a * y), ('1mh', 1 - h)):
            lo('Re_' + nm, v.real)
        # local images (A1 §04 inclusions): p0 = P-^, h0 = h^, a y, -P+_l(w), a w, P+_l(w)
        zlw = (w - cp) / rp_
        Ppl = 1 + (w - 1) * Pel.at(zlw)
        for nm, x in (('loc_neg_ay', (a * y - cm) / rm_), ('loc_pos_p0', (Pm - cp) / rp_), ('loc_neg_mp0', (-Pm - cm) / rm_),
                      ('loc_neg_h0', (h - cm) / rm_), ('loc_neg_mPpl', (-Ppl - cm) / rm_), ('loc_neg_aw', (a * w - cm) / rm_),
                      ('glob_pos_Ppl', (Ppl - Cg) / rg), ('glob_neg_mPpl', ((1 + Ppl).sqrt() - cg) / Rg),
                      ('glob_neg_mp0', ((1 + Pm).sqrt() - cg) / Rg), ('glob_neg_h0', ((1 - h).sqrt() - cg) / Rg),
                      ('glob_pos_p0', uPm), ('loc_pos_w', zlw)):
            hi(nm, x.abs_upper())
        # A1 §09 bounds at p0, h0
        u_mp0 = (-Pm - cm) / rm_
        lo('absKlp_mp0', Pdkl.at(u_mp0).abs_lower() / rm_)
        hi('absKlpp_mp0', Pddkl.at(disk(u_mp0, arb(10) ** (-20))).abs_upper() / (rm_ * rm_))
        u_p0 = (Pm - cp) / rp_
        lo('absVl_p0', Pvl.at(u_p0).abs_lower())
        hi('absVlp_p0', Pdvl.at(disk(u_p0, arb(10) ** (-20))).abs_upper() / rp_)
        lo('abs_h0', h.abs_lower())
        hi('absKlp_h0', Pdkl.at(disk((h - cm) / rm_, arb(10) ** (-20))).abs_upper() / rm_)
        hi('abs_Bhat', B.abs_upper())
    for k, v in st.items():
        res['cell_' + k] = float(v.mid())
    for k in ('glob_abs_uPp', 'glob_abs_uPm', 'glob_abs_mPp', 'glob_abs_mPm', 'glob_abs_aw', 'glob_abs_ay', 'glob_abs_h'):
        chk('lt_.97_' + k, fup(st[k]), bool(st[k] < arb(fmpq(97, 100))))
    chk('w_minus_1_gt_.14', fdn(st['abs_w_minus_1']), bool(st['abs_w_minus_1'] > arb(fmpq(14, 100))))
    for k in ('Re_1pPp', 'Re_1pPm', 'Re_1maw', 'Re_1may', 'Re_1mh'):
        chk('gt_.10_' + k, fdn(st[k]), bool(st[k] > arb(fmpq(10, 100))))
    for k in ('loc_neg_ay', 'loc_pos_p0', 'loc_neg_mp0', 'loc_neg_h0', 'loc_neg_mPpl', 'loc_neg_aw', 'glob_pos_Ppl',
              'glob_neg_mPpl', 'glob_neg_mp0', 'glob_neg_h0', 'glob_pos_p0'):
        chk('lt_.98_' + k, fup(st[k]), bool(st[k] < arb(fmpq(98, 100))))
    chk('loc_pos_w_lt_.995', fup(st['loc_pos_w']), bool(st['loc_pos_w'] < arb(fmpq(995, 1000))))
    # endpoints -1, a, beta_l in the negative intersection
    for nm, x in (('m1', acb(-1)), ('a', a), ('betal', bl)):
        g1 = ((x - cm) / rm_).abs_upper()
        g2 = (((1 - x).sqrt() - cg) / Rg).abs_upper()
        chk(f'endpoint_{nm}_local_lt_.98', fup(g1), bool(g1 < arb(fmpq(98, 100))))
        chk(f'endpoint_{nm}_global_lt_.98', fup(g2), bool(g2 < arb(fmpq(98, 100))))
    # lower / upper bounds of A1 §09 (lower bounds on the whole disc need nonvanishing: winding tested below)
    paper_d = arb(10) ** (-27)      # generous Cauchy allowance (radius .02, chart factors) for the paper's error in derivatives
    chk('Klp_mp0_gt_.3', fdn(st['absKlp_mp0']), bool(st['absKlp_mp0'] - paper_d > arb(fmpq(3, 10))))
    chk('Klpp_lt_1e5', fup(st['absKlpp_mp0']), bool(st['absKlpp_mp0'] + paper_d < 100000))
    chk('Vl_p0_gt_.4', fdn(st['absVl_p0']), bool(st['absVl_p0'] - ERR > arb(fmpq(4, 10))))
    chk('Vlp_lt_20', fup(st['absVlp_p0']), bool(st['absVlp_p0'] + paper_d < 20))
    chk('h0_gt_.2', fdn(st['abs_h0']), bool(st['abs_h0'] > arb(fmpq(2, 10))))
    chk('Klp_h0_lt_60', fup(st['absKlp_h0']), bool(st['absKlp_h0'] + paper_d < 60))
    chk('Bhat_lt_4', fup(st['abs_Bhat']), bool(st['abs_Bhat'] < 4))
    chk('rho_l_gt_.08', fdn(lb(rl)), bool(lb(rl) - ERR > arb(fmpq(8, 100))))
    # winding (zero) of K_l'(-p0(xi)), V_l(p0(xi)), h0(xi) along the circle: image polygon through node values,
    # each chord within the union of two cell enclosures whose convex hull misses 0
    def wind(fun):
        vals = []
        cells = []
        for m in range(Nc):
            xc = acb(arb(fmpq(2 * m, Nc))).exp_pi_i()
            vals.append(fun(disk(xc, arb(0))))
            cells.append(fun(xis[m]))
        tot = arb(0)
        good = True
        for m in range(Nc):
            m2 = (m + 1) % Nc
            c1, c2 = vals[m], vals[m2]
            r_ = ub(cells[m] - c1).max(ub(cells[m2] - c2))
            if not (seg_lower(c1, c2) > r_):
                good = False
            tot += (c2 / c1).arg()
        return good, tot / (2 * arb.pi())

    def f_klp(xi):
        Pm = 1 - q * PB.at(xi)
        return Pdkl.at((-Pm - cm) / rm_)

    def f_vl(xi):
        Pm = 1 - q * PB.at(xi)
        return Pvl.at((Pm - cp) / rp_)
    for nm, fun in (('Klp_mp0', f_klp), ('Vl_p0', f_vl), ('h0', lambda xi: Ph.at(xi))):
        g_, wn = wind(fun)
        chk(f'winding0_{nm}', float(wn.mid()), g_ and bool(wn.abs_upper() < arb(fmpq(1, 4))))
    # ---- function comparisons on the positive disc (polynomials of degree < 680 in xi): N2 = 2048 roots, zero tail ----
    N2 = 2048
    Lpos = (1 / (arb.pi() * (nl - 1) / (2 * N2)).cos()).upper()
    mxV = mxE = arb(0)
    for m in range(N2):
        xi = acb(arb(fmpq(2 * m, N2))).exp_pi_i()
        w = Cg + rg * xi
        zl = (w - cp) / rp_
        mxV = mxV.max(ub(acb_poly(Vc)(xi) - acb_poly(vl)(zl)))
        mxE = mxE.max(ub(acb_poly(Ec)(xi) - acb_poly(el)(zl) / q))
    bV = Lpos * mxV + ERR + EPSZ
    bE = Lpos * mxE + ERR / lb(q) + EPSZ
    tol26 = arb(10) ** (-26)
    chk('V_minus_Vl', fup(bV), bool(bV < tol26))
    chk('E_minus_Dl_over_q', fup(bE), bool(bE < tol26))
    chk('beta_minus_betal', fup(ub(be - bl) + ERR + EPSZ), bool(ub(be - bl) + ERR + EPSZ < tol26))
    chk('rho_minus_rhol', fup(ub(rhog - rl) + ERR + EPSZ), bool(ub(rhog - rl) + ERR + EPSZ < tol26))
    chk('d_minus_taul_over_a', fup(ub(dg - tl / a) + ERR / lb(a) + EPSZ), bool(ub(dg - tl / a) + ERR / lb(a) + EPSZ < tol26))
    # ---- uniform comparisons on the negative disc (analytic in xi): mesh lemma (4), D = 10000, N, l = 384 ----
    D, l = 10000, 384
    Lneg = (1 / (arb.pi() * D / (2 * N)).cos()).upper()
    Kl = acb_poly(kl); Vl = acb_poly(vl); Kg = acb_poly(Kc); Bg = acb_poly(Bc); hg = acb_poly(hc)
    m1 = m2 = m3 = arb(0)
    for m in range(N):
        xi = acb(arb(fmpq(2 * m, N))).exp_pi_i()
        cy = cg + Rg * xi
        y = 1 - cy * cy
        p0 = 1 - q * Bg(xi)
        h0 = hg(xi)
        m1 = m1.max(ub(Kl((-p0 - cm) / rm_) - tl * Kl((a * y - cm) / rm_)))
        m2 = m2.max(ub(Bg(xi) / Vl((p0 - cp) / rp_) - h0 * h0))
        m3 = m3.max(ub(Kl((h0 - cm) / rm_) - rl * Kg(xi)))
    res['node_max_c1'] = float(m1.mid()); res['node_max_c2'] = float(m2.mid()); res['node_max_c3'] = float(m3.mid())
    # tails: jet majorants in xi (global coefficient sums), delta = 1/50
    dl = arb(fmpq(1, 50))
    tails = neg_tails(Kc, Bc, hc, kl, vl, q, a, cg, Rg, cm, rm_, cp, rp_, tl, rl, dl, st)
    from math import lgamma, log
    def dbound(Delta):
        lbin = arb(lgamma(D + 2) - lgamma(l + 1) - lgamma(D + 2 - l)) - arb(fmpq(1, 10 ** 6))
        return (Delta / dl ** l / lbin.exp() * (1 + arb(D + 1) / (2 * l - 1)).sqrt()).upper()
    dd = [dbound(t) for t in tails]
    res['tail_Delta'] = [float(t.mid()) for t in tails]; res['tail_d'] = [float(t.mid()) for t in dd]
    paper1 = ERR + ERR * 8 + arb(fmpq(12, 100)) * ERR      # K_l, tau_l errors (||K_l|| < 8, |tau_l| < .12)
    c1 = Lneg * m1 + (1 + Lneg) * dd[0] + paper1 + EPSZ
    c2 = Lneg * m2 + (1 + Lneg) * dd[1] + ERR * 30 + EPSZ     # |B^|/|V_l|^2 * 1e-32 <= 4/.16 * 1e-32
    c3 = Lneg * m3 + (1 + Lneg) * dd[2] + ERR * 60 + EPSZ
    chk('K_mp0_minus_tau_K_ay', fup(c1), bool(c1 < arb(10) ** (-30)))
    chk('B_over_Vl_minus_h0sq', fup(c2), bool(c2 < arb(10) ** (-28)))
    chk('Kl_h0_minus_rho_K', fup(c3), bool(c3 < arb(10) ** (-27)))
    # ---- coincidence at one interior point y* = beta_l ----
    ys = bl
    zl = (ys - cm) / rm_
    xs = ((1 - ys).sqrt() - cg) / Rg
    e1 = ub(acb_poly(pl)(zl) - (1 - q * Bg(xs))) + 2 * ERR + EPSZ
    e2 = ub(acb_poly(sl)(zl) - hg(xs)) + 2 * ERR + EPSZ
    chk('coincide_Pm', fup(e1), bool(e1 < arb(10) ** (-30)))
    chk('coincide_h', fup(e2), bool(e2 < arb(10) ** (-30)))
    # ---- eigenvalue ----
    e3 = ub(q * zeta_l - ellg) + ub(q) * SERR + EPSZ
    chk('q_zeta_minus_ell', fup(e3), bool(e3 < arb(10) ** (-13)))
    res['all_ok'] = bool(ok)
    res['time'] = round(time.time() - t0, 1)
    Path(outp).write_text(json.dumps(res, indent=1))
    print(json.dumps(res))
    sys.exit(0 if ok else 1)


def seg_lower(c1, c2):
    d = c2 - c1
    dd = (d * d.conjugate()).real
    if not (dd.lower() > 0):
        return c1.abs_lower().min(c2.abs_lower()).lower()
    t = -(c1 * d.conjugate()).real / dd
    base = c1.abs_lower().min(c2.abs_lower()).lower()
    if t.lower() > 1 or t.upper() < 0:
        return base
    return ((c1.conjugate() * d).imag.abs_lower() / dd.sqrt().upper()).lower().min(base)


def neg_tails(Kc, Bc, hc, kl, vl, q, a, cg, Rg, cm, rm, cp, rp, tl, rl, dl, st):
    """xi-jet majorants (mode x, delta = dl) of the three negative-disc comparison functions."""
    def ser(c):
        s, d = arb(0), arb(0)
        f = arb(1)
        g = 1 + dl
        for x in c:
            ax = x.abs_upper()
            s += ax
            d += ax * (f - 1)
            f = f * g
        return M(s, d)
    B = ser(Bc); h = ser(hc); K = ser(Kc)
    xi = M(1, dl)
    cy = M(cg.abs_upper()) + M(Rg.abs_upper()) * xi
    y = 1 + cy * cy
    p0 = (1 + M(q.abs_upper()) * B)
    u1 = ((p0 + M(cm.abs_upper())) * M(1 / rm)).fix(st['loc_neg_mp0'])
    u2 = ((M(a.abs_upper()) * y + M(cm.abs_upper())) * M(1 / rm)).fix(st['loc_neg_ay'])
    u3 = ((p0 + M(cp.abs_upper())) * M(1 / rp)).fix(st['loc_pos_p0'])
    u4 = ((h + M(cm.abs_upper())) * M(1 / rm)).fix(st['loc_neg_h0'])
    kc = [M(x.abs_upper()) for x in kl]
    vc = [M(x.abs_upper()) for x in vl]
    f1 = mcomp(kc, u1) + M(tl.abs_upper()) * mcomp(kc, u2)
    Vl_ = mcomp(vc, u3)
    from mj import recip
    f2 = B * recip(Vl_, st['absVl_p0']) + h * h
    f3 = mcomp(kc, u4) + M(rl.abs_upper()) * K
    return [f1.d, f2.d, f3.d]


if __name__ == '__main__':
    main()
