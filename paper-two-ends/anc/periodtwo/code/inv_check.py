"""K7 node part: rigorous (Arb) finite-column tests of A3 §§4-5 at the parameter nodes z_k = 1.001 exp(2 pi i k/4096).

usage: inv_check.py shape.npy spec.npy n cvals_dir k0 k1 out.jsonl Ms [neg|-] [nv_shape nv_spec nvstep]

For each node and each derivative (sp = 0 shape DF, sp = 1 spectral D_Z G), with Cprop = C(z_k) (ball values from
inv_cval.py) and the real Takenaka coordinates (Jcols = first 84 V, first 88 K, 3 scalars):
  * U C on the Ms = 800 roots of each spatial circle (U = -M^{-1}(N alpha + D_col t), pointwise, A1 §06), T C scalar rows;
  * the interpolating polynomials p of the two active function rows (DFT), their exact low projections with the first
    800 Taylor coefficients of the basis columns, Edef = Jcols - Cprop + [P(vC); P(jC); T_sc Cprop] (HS norm),
    Hout = high parts by Parseval subtraction (HS norm), sup of every U C row (sup|p| <= sqrt(Ms) max_m |row(xi_m)|),
    and the rows of Cprop_scal;
  * output per node: the four node quantities (without the interpolation errors, which are added by the aggregator
    from A1 section 11 (4) with K_x = torus env row bound x CHS).
"""
import sys, json, math, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import numpy as np
from flint import acb, arb, acb_mat, fmpq, ctx
import mp
from pred import Pred, node_weights, eval_at_nodes
from basis import BV, BK

NV, NK = BV.dim, BK.dim
JCOLS = list(range(BV.nkept)) + list(range(NV, NV + BK.nkept)) + [220, 221, 222]


def fup(x):
    v = float(x.upper().mid())
    return math.nextafter(math.nextafter(v, math.inf), math.inf)


def ub(x):
    return x.abs_upper().upper()


def lowprec(x):
    """re-enclose an acb at the current (lower) precision."""
    return acb(x.real, x.imag) + 0


def main():
    shp, spc, n, cvd, k0, k1, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
    Ms = int(sys.argv[8])
    NEG = len(sys.argv) > 9 and sys.argv[9] == 'neg'     # negative control: a wrong inverse (C scaled by 1 + 1e-2)
    t0 = time.time()
    out = open(outp, 'w')
    out.write(json.dumps({'params': dict(n=n, k0=k0, k1=k1, Ms=Ms, shape=shp, spec=spc, cvals=cvd)}) + '\n')
    ctx.prec = 256
    PX, PZ = Pred(shp), Pred(spc)
    ks = list(range(k0, k1))
    if len(sys.argv) > 12:      # precomputed node values (nodevals.py) on a grid containing the 4096 grid
        from nodevals import NodeVals
        stp = int(sys.argv[12])
        Xs = NodeVals(sys.argv[10], 0, stp).get(ks, list(range(PX.nser)), 0)
        Zs = NodeVals(sys.argv[11], 0, stp).get(ks, list(range(PZ.nser)), 0)
    else:
        W = node_weights(ks, 4096, PX.Kz)
        Xs = eval_at_nodes(PX, *W, list(range(PX.nser)))
        if PZ.Kz != PX.Kz:
            W = node_weights(ks, 4096, PZ.Kz)
        Zs = eval_at_nodes(PZ, *W, list(range(PZ.nser)))
    # Taylor coefficients (first Ms) of the basis columns, exact truncated series
    PhiV, PhiK = taylor_tables(Ms)
    # C values at the nodes
    cv = np.load(Path(cvd) / 'cvals_all.npy', mmap_mode='r')       # (2049, 2*223*175, 3)
    out.write(json.dumps({'note': f'setup {time.time() - t0:.1f}s'}) + '\n')
    for r, k in enumerate(ks):
        tk = time.time()
        ctx.prec = 128          # node pieces (the node bounds are O(1e-2) or larger; 128 bits leave > 1e25 of room)
        z = acb(arb(fmpq(1001, 1000))) * acb(arb(fmpq(2 * k, 4096))).exp_pi_i()
        X, Z = Xs[r], Zs[r]
        nd = mp.Node(z, n, Ms)
        P = nd.pieces(X)
        a, q, R = nd.a, nd.q, nd.R
        w, y = nd.w, nd.y
        R_ = R
        # basis evaluations at prec 128 (product chains of about 100 factors), then the pointwise elimination at prec 64
        ctx.prec = 128
        bVp = [BV.values_b(u) for u in P['uPp'].x]
        bVm = [BV.values_b(u) for u in P['uPm'].x]
        bKh = [BK.values_b(u) for u in P['xh'].x]
        dKP = [BK.divided_b(u, P['xm1']) for u in P['xPp'].x]
        dKM = [BK.divided_b(u, P['xm1']) for u in P['xPm'].x]
        dKaw = [BK.divided_b(u, P['xa']) for u in P['xaw'].x]
        dKay = [BK.divided_b(u, P['xa']) for u in P['xay'].x]
        bKm1 = BK.values_b(P['xm1'])
        bKa = BK.values_b(P['xa'])
        bKb, dbKb = BK.values_b(P['xb'], deriv=True)
        # beta point (y = beta inside the y-disk)
        be = P['be']
        xb = P['xb']
        hB = acb_poly_eval(P['hc'], xb); BB = acb_poly_eval(P['Bc'], xb)
        PmB = 1 - q * BB
        uPmB = (PmB - nd.C) / nd.r
        sPmB, xPmB = nd.rootc(-PmB)
        sayB, xayB = nd.rootc(a * be)
        dK = mp.dco(P['Kc'])
        KdPmB = -acb_poly_eval(dK, xPmB) / (2 * R * sPmB)
        VPmB = acb_poly_eval(P['Vc'], uPmB); dVPmB = acb_poly_eval(mp.dco(P['Vc']), uPmB) / nd.r
        Qa = mp.quot(P['Kc'], P['xa'])
        DKayB = -acb_poly_eval(Qa, xayB) / (R * (sayB + P['sa']))
        bVmB = BV.values_b(uPmB)
        dKMB = BK.divided_b(xPmB, P['xm1'])
        dKayB = BK.divided_b(xayB, P['xa'])
        dxi_b = -1 / (2 * R * P['sb'])
        ddxi_b = -1 / (4 * R * (1 - be) * P['sb'])
        hp = acb_poly_eval(mp.dco(P['hc']), xb) * dxi_b
        Kpp = acb_poly_eval(mp.dco(dK), xb) * dxi_b * dxi_b + acb_poly_eval(dK, xb) * ddxi_b
        Ka = acb_poly_eval(P['Kc'], P['xa'])
        rec = {'k': k, 'Ms': Ms}
        ctx.prec = 64
        d, rho = P['d'], P['rho']
        ell = Z[5 * n + 2]
        vv = mp.vals_of(Z[0:n], Ms)
        Hv = mp.vals_of(Z[2 * n:3 * n], Ms)
        HvB = acb_poly_eval(Z[2 * n:3 * n], xb)
        # Pointwise elimination once (shape derivative, nu = lam = 1).  The spectral derivative (nu = q, lam = ell)
        # scales the V and K blocks of e, b by q and of v, H by q/ell; j = (r5 - kdh H)/(-rho) splits as
        # A (the r5 part, the same for both) + B (the H part, scaled by q/ell).  Scalar columns per derivative.
        VK_v, JA, JB, SC = [], [], [], {0: ([], []), 1: ([], [])}
        z0V, z3 = [acb(0)] * NV, [acb(0)] * 3
        ij = 1 / (-rho)
        for m in range(Ms):
            E, h, B, Kv = P['Ev'].x[m], P['hv'].x[m], P['Bv'].x[m], P['Kv'].x[m]
            fP = -1 / (R * (P['sPp'].x[m] + P['sm1'])); fM = -1 / (R * (P['sPm'].x[m] + P['sm1']))
            fAW = -1 / (R * (P['saw'].x[m] + P['sa'])); fAY = -1 / (R * (P['say'].x[m] + P['sa']))
            ym1 = y.x[m] - 1
            DKaw_m, DKay_m = P['DKaw'].x[m], P['DKay'].x[m]
            iKP, iKM = 1 / P['KdPp'].x[m], 1 / P['KdPm'].x[m]
            me = P['Vv'].x[m] - q * (w.x[m] - 1) * P['dVPp'].x[m]
            mb = 1 + q * h * h * P['dVPm'].x[m]
            VPm_m = P['VPm'].x[m]
            kdh = P['Kdh'].x[m]
            c3 = -iKP * E * fP; c3b = -iKP * d * fAW
            eK = [c3 * p1 + c3b * p2 for p1, p2 in zip(dKP[m], dKaw[m])]
            c4 = -iKM * B * fM; c4b = iKM * d * ym1 * fAY
            bK = [c4 * p1 + c4b * p2 for p1, p2 in zip(dKM[m], dKay[m])]
            iv = 1 / E
            iH = 1 / (-2 * h * VPm_m)
            cv2 = -me * iv
            VK_v.append([iv * t for t in bVp[m]] + [cv2 * t for t in eK])
            ch1, ch2 = h * h * iH, -mb * iH
            HV = [ch1 * t for t in bVm[m]]
            HK = [ch2 * t for t in bK]
            cj = -kdh * ij
            JA.append([ij * (-t) for t in bKh[m]])
            JB.append([cj * t for t in HV] + [cj * t for t in HK])
            for sp in (0, 1):
                lam = acb(1) if sp == 0 else ell
                if sp == 0:
                    esc = [acb(0), -DKaw_m * iKP, acb(0)]; bsc = [acb(0), ym1 * DKay_m * iKM, acb(0)]
                    r1sc = z3; r2sc = z3; r5sc = [acb(0), acb(0), Kv]
                else:
                    esc = [acb(0), -q * d / rho * DKaw_m * iKP, acb(0)]; bsc = [acb(0), q * d / rho * ym1 * DKay_m * iKM, acb(0)]
                    r1sc = [acb(0), acb(0), -E * vv.x[m]]; r2sc = [acb(0), acb(0), 2 * h * VPm_m * Hv.x[m]]
                    r5sc = [acb(0), Kv, acb(0)]
                ivl, iHl = iv / lam, iH / lam
                vsc = [(t1 - me * t2) * ivl for t1, t2 in zip(r1sc, esc)]
                Hsc = [(t1 - mb * t2) * iHl for t1, t2 in zip(r2sc, bsc)]
                jsc = [(t1 - kdh * t2) * ij for t1, t2 in zip(r5sc, Hsc)]
                SC[sp][0].append(vsc); SC[sp][1].append(jsc)
        # matrices (entries computed at prec 64): U_v = c VK_v (+) S_v, U_j = A + c B (+) S_j, c = 1 or q/ell
        M_vk = acb_mat(Ms, NV + NK, [t for row in VK_v for t in row])
        M_a = acb_mat(Ms, NV + NK, [t for row in JA for t in ([acb(0)] * NV + row)])
        M_b = acb_mat(Ms, NV + NK, [t for row in JB for t in row])
        for sp in (0, 1):
            lam, nu = (acb(1), acb(1)) if sp == 0 else (ell, q)
            csp = acb(1) if sp == 0 else q / ell
            # T scalar rows: -H_out(beta), -j'(beta), -(j(-1) - a d j(a)), plus (I - J_sc) on the scalar inputs
            f2 = [nu * hB * hB * t for t in bVmB] + [acb(0)] * NK + [acb(0)] * 3
            fMB = -1 / (R * (sPmB + P['sm1'])); fAYB = -1 / (R * (sayB + P['sa']))
            f4 = [acb(0)] * NV + [-nu * (BB * fMB * p1 - d * (be - 1) * fAYB * p2) for p1, p2 in zip(dKMB, dKayB)] + [acb(0)] * 3
            if sp == 0:
                f4[221] = (be - 1) * DKayB
            else:
                f4[221] = q * d / rho * (be - 1) * DKayB
                f2[222] = 2 * hB * VPmB * HvB
            mbB = 1 + q * hB * hB * dVPmB
            Hrow = [(t2 - mbB * (t4 / KdPmB)) / (-2 * lam * hB * VPmB) for t2, t4 in zip(f2, f4)]
            Jsc = [[hp - 1, acb(0), acb(0)], [Kpp, acb(0), acb(0)], [acb(0), -a * Ka * (d / rho if sp else 1), acb(0)]]
            S1 = [-t for t in Hrow]
            S2 = [acb(0)] * NV + [-t * dxi_b for t in dbKb] + [acb(0)] * 3
            S3 = [acb(0)] * NV + [-(t1 - a * d * t2) for t1, t2 in zip(bKm1, bKa)] + [acb(0)] * 3
            for i_, Srow in enumerate((S1, S2, S3)):
                for j_c in range(3):
                    Srow[220 + j_c] = Srow[220 + j_c] + (1 if i_ == j_c else 0) - Jsc[i_][j_c]
            base = sp * 223 * 175
            cent = cv[k, base:base + 223 * 175]
            centl = [acb(arb(float(c[0]), float(c[2])), arb(float(c[1]), float(c[2]))) for c in cent]
            if NEG:
                fneg = acb(arb(1) + arb(10) ** -2)
                centl = [t * fneg for t in centl]
            Cm = acb_mat(223, 175, centl)
            Cf = acb_mat(NV + NK, 175, centl[:(NV + NK) * 175])
            Cs = acb_mat(3, 175, centl[(NV + NK) * 175:])
            Sv = acb_mat(Ms, 3, [t for row in SC[sp][0] for t in row])
            Sj = acb_mat(Ms, 3, [t for row in SC[sp][1] for t in row])
            UCv = (M_vk * Cf) * csp + Sv * Cs
            UCj = (M_a + M_b * csp) * Cf + Sj * Cs
            Tsc = acb_mat(3, 223, [t for row in (S1, S2, S3) for t in row])
            TCs = Tsc * Cm
            # projections of the two active rows: interpolant coefficients by one DFT per column (C level)
            proj = {}
            for nm, Mv, Phi in (('v', UCv, PhiV), ('j', UCj, PhiK)):
                cols = Mv.transpose().tolist()
                pcT = acb_mat([acb.dft(col) for col in cols]) * (acb(1) / Ms)      # 175 x Ms
                pc = pcT.transpose()                                            # Ms x 175
                low = Phi * pc
                tot = sqsum_upper(pcT)                                          # sum |pc|^2 (upper)
                lo2 = sqsum_lower(low)                                          # sum |low|^2 (lower)
                proj[nm] = (low, tot, lo2)
            # Edef = Jcols - C + [lowV; lowK; T_sc C]
            Jsel = acb_mat(223, 175, [acb(1) if i == JCOLS[c] else acb(0) for i in range(223) for c in range(175)])
            lowstack = acb_mat(proj['v'][0].tolist() + proj['j'][0].tolist() + TCs.tolist())
            Edef = Jsel - Cm + lowstack
            e2 = sqsum_upper(Edef)
            hv2 = (proj['v'][1] - proj['v'][2]) + (proj['j'][1] - proj['j'][2])
            csc = arb(0)
            for row in Cs.tolist():
                csc = csc.max(sum((t.abs_upper() ** 2 for t in row), arb(0)).sqrt())
            cop = sqsum_upper(Cm)
            rec[f'E_{sp}'] = fup(e2.sqrt())
            rec[f'H_{sp}'] = fup(hv2.upper().max(arb(0)).sqrt()) if hv2.upper() > 0 else 0.0
            rec[f'Csc_{sp}'] = fup(csc)
            rec[f'CHS_{sp}'] = fup(cop.sqrt())

        rec['time'] = round(time.time() - tk, 1)
        out.write(json.dumps(rec) + '\n')
        out.flush()
    out.write(json.dumps({'note': f'done {time.time() - t0:.1f}s'}) + '\n')


def sqsum_upper(M):
    """upper bound of sum |m_ij|^2 (entry by entry; cheaper than a Gram product for these shapes)."""
    tot = arb(0)
    for t in M.entries():
        a = t.abs_upper()
        tot += a * a
    return tot.upper()


def sqsum_lower(M):
    tot = arb(0)
    for t in M.entries():
        a = t.abs_lower()
        tot += a * a
    return tot.lower()


def taylor_tables(Ms):
    """first Ms Taylor coefficients of the basis columns as acb_mat at prec 64 (z-independent: computed once at prec 128
    and cached as exact float midpoints with outward radii; re-read as balls containing the computed values)."""
    cache = Path(__file__).resolve().parent.parent / 'data' / f'taylor_{Ms}.npy'
    if not cache.exists():
        old = ctx.prec
        ctx.prec = 128
        rows = BV.taylor_b(Ms) + BK.taylor_b(Ms)
        arr = np.zeros((len(rows), Ms, 3))
        for i, r in enumerate(rows):
            for m, t in enumerate(r):
                rm, im = float(t.real.mid()), float(t.imag.mid())
                e = (t - acb(rm, im)).abs_upper()
                arr[i, m] = (rm, im, fup(e))
        ctx.prec = old
        tmp = cache.with_suffix('.tmp.npy')
        np.save(tmp, arr)
        tmp.replace(cache)
    arr = np.load(cache)
    ctx.prec = 64
    def mk(lo, hi):
        return acb_mat(hi - lo, Ms, [acb(arb(arr[i, m, 0]), arb(arr[i, m, 1])) + acb(arb(0, arr[i, m, 2]), arb(0, arr[i, m, 2]))
                                     for i in range(lo, hi) for m in range(Ms)])
    return mk(0, NV), mk(NV, NV + NK)


def acb_poly_eval(coefs, x):
    return mp.acb_poly(coefs)(x)        # wrapping-free evaluation (mp.acb_poly)


if __name__ == '__main__':
    main()
