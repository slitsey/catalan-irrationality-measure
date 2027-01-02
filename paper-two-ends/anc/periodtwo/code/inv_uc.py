# UC supplement (1 Jan 15:10): the five-row inverse check of 31 Dec (Ms = 800), used only for ||UC|| at the nodes where the
# envelope bound exceeds 9e4 (cert_agg takes UC_s from out/inv_uc; E, H, Csc, CHS stay those of out/inv).
"""K7 node part: rigorous (Arb) finite-column tests of A3 §§4-5 at the parameter nodes z_k = 1.001 exp(2 pi i k/4096).

usage: inv_check.py shape.npy spec.npy n cvals_dir k0 k1 out.jsonl Ms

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
    t0 = time.time()
    out = open(outp, 'w')
    out.write(json.dumps({'params': dict(n=n, k0=k0, k1=k1, Ms=Ms, shape=shp, spec=spc, cvals=cvd)}) + '\n')
    ctx.prec = 256
    PX, PZ = Pred(shp), Pred(spc)
    ks = list(range(k0, k1))
    W = node_weights(ks, 4096, PX.Kz)
    Xs = eval_at_nodes(PX, *W, list(range(PX.nser)))
    if PZ.Kz != PX.Kz:
        W = node_weights(ks, 4096, PZ.Kz)
    Zs = eval_at_nodes(PZ, *W, list(range(PZ.nser)))
    # Taylor coefficients (first Ms) of the basis columns, exact truncated series
    ctx.prec = 128
    TV = BV.taylor_b(Ms)
    TK = BK.taylor_b(Ms)
    ctx.prec = 64
    PhiV = acb_mat(NV, Ms, [lowprec(TV[i][m]) for i in range(NV) for m in range(Ms)])
    PhiK = acb_mat(NK, Ms, [lowprec(TK[i][m]) for i in range(NK) for m in range(Ms)])
    # C values at the nodes
    cv = np.load(Path(cvd) / 'cvals_all.npy', mmap_mode='r')       # (2049, 2*223*175, 3)
    out.write(json.dumps({'note': f'setup {time.time() - t0:.1f}s'}) + '\n')
    for r, k in enumerate(ks):
        tk = time.time()
        ctx.prec = 256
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
        rec = {'k': k}
        for sp in (0, 1):
            ctx.prec = 64
            if sp == 0:
                lam, nu = acb(1), acb(1)
            else:
                lam, nu = Z[5 * n + 2], q
            d, rho = P['d'], P['rho']
            vv = mp.vals_of(Z[0:n], Ms) if sp else None
            Hv = mp.vals_of(Z[2 * n:3 * n], Ms) if sp else None
            HvB = acb_poly_eval(Z[2 * n:3 * n], xb) if sp else None
            # rows of U as lists (Ms) of 223-vectors
            Uv, Ue, UH, Ub, Uj = [], [], [], [], []
            fac = -1 / (R * (P['sPp'] + P['sm1']))
            for m in range(Ms):
                E, h, B, Kv = P['Ev'].x[m], P['hv'].x[m], P['Bv'].x[m], P['Kv'].x[m]
                fP = -1 / (R * (P['sPp'].x[m] + P['sm1'])); fM = -1 / (R * (P['sPm'].x[m] + P['sm1']))
                fAW = -1 / (R * (P['saw'].x[m] + P['sa'])); fAY = -1 / (R * (P['say'].x[m] + P['sa']))
                # rhs = -(N alpha + D_col t)
                r1 = [nu * t for t in bVp[m]] + [acb(0)] * NK + [acb(0)] * 3
                r2 = [nu * h * h * t for t in bVm[m]] + [acb(0)] * NK + [acb(0)] * 3
                r3 = [acb(0)] * NV + [-nu * (E * fP * p1 + d * fAW * p2) for p1, p2 in zip(dKP[m], dKaw[m])] + [acb(0)] * 3
                ym1 = y.x[m] - 1
                r4 = [acb(0)] * NV + [-nu * (B * fM * p1 - d * ym1 * fAY * p2) for p1, p2 in zip(dKM[m], dKay[m])] + [acb(0)] * 3
                r5 = [acb(0)] * NV + [-t for t in bKh[m]] + [acb(0)] * 3
                DKaw_m, DKay_m = P['DKaw'].x[m], P['DKay'].x[m]
                if sp == 0:
                    r3[221] = -DKaw_m
                    r4[221] = ym1 * DKay_m
                    r5[222] = Kv
                else:
                    r3[221] = -q * d / rho * DKaw_m
                    r4[221] = q * d / rho * ym1 * DKay_m
                    r5[221] = Kv
                    r1[222] = -E * vv.x[m]
                    r2[222] = 2 * h * P['VPm'].x[m] * Hv.x[m]
                iKP, iKM = 1 / P['KdPp'].x[m], 1 / P['KdPm'].x[m]
                me = P['Vv'].x[m] - q * (w.x[m] - 1) * P['dVPp'].x[m]
                mb = 1 + q * h * h * P['dVPm'].x[m]
                iv = 1 / (lam * E)
                iH = 1 / (-2 * lam * h * P['VPm'].x[m])
                ij = 1 / (-rho)
                kdh = P['Kdh'].x[m]
                e_ = [t * iKP for t in r3]
                b_ = [t * iKM for t in r4]
                v_ = [(t1 - me * t2) * iv for t1, t2 in zip(r1, e_)]
                H_ = [(t1 - mb * t2) * iH for t1, t2 in zip(r2, b_)]
                j_ = [(t1 - kdh * t2) * ij for t1, t2 in zip(r5, H_)]
                for L_, row in ((Uv, v_), (Ue, e_), (UH, H_), (Ub, b_), (Uj, j_)):
                    L_.append(row)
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
            # to prec 64 matrices
            ctx.prec = 64
            base = sp * 223 * 175
            cent = cv[k, base:base + 223 * 175]
            Cm = acb_mat(223, 175, [acb(arb(float(c[0]), float(c[2])), arb(float(c[1]), float(c[2]))) for c in cent])
            res = {}
            UC = []
            for nm, Lrows in (('v', Uv), ('e', Ue), ('H', UH), ('b', Ub), ('j', Uj)):
                Um = acb_mat(Ms, 223, [t for row in Lrows for t in row])      # entries already computed at prec 64
                UC.append((nm, Um * Cm))
            Tsc = acb_mat(3, 223, [t for row in (S1, S2, S3) for t in row])
            TCs = Tsc * Cm
            # projections of the two active rows
            proj = {}
            for nm, Phi in (('v', PhiV), ('j', PhiK)):
                Mv = dict(UC)[nm]
                pc = acb_mat(Ms, 175)
                for c in range(175):
                    col = acb.dft([Mv[m, c] for m in range(Ms)])
                    for m in range(Ms):
                        pc[m, c] = col[m] / Ms
                low = Phi * pc
                tot = arb(0)
                lo2 = arb(0)
                for c in range(175):
                    for m in range(Ms):
                        tot += pc[m, c].abs_upper() ** 2
                    for i in range(Phi.nrows()):
                        lo2 += low[i, c].abs_lower() ** 2
                proj[nm] = (low, tot, lo2)
            # Edef = Jcols - C + [lowV; lowK; T_sc C]
            e2 = arb(0)
            for c in range(175):
                jc = JCOLS[c]
                for i in range(223):
                    if i < NV:
                        tval = proj['v'][0][i, c]
                    elif i < NV + NK:
                        tval = proj['j'][0][i - NV, c]
                    else:
                        tval = TCs[i - NV - NK, c]
                    ev = (1 if i == jc else 0) - Cm[i, c] + tval
                    e2 += ev.abs_upper() ** 2
            hv2 = (proj['v'][1] - proj['v'][2]) + (proj['j'][1] - proj['j'][2])
            sq = arb(Ms).sqrt()
            ucmax = arb(0)
            for nm, Mt in UC:
                mx = arb(0)
                for m in range(Ms):
                    s2_ = arb(0)
                    for c in range(175):
                        s2_ += Mt[m, c].abs_upper() ** 2
                    mx = mx.max(s2_.sqrt())
                ucmax = ucmax.max(mx * sq)
            csc = arb(0)
            for i in range(220, 223):
                s2_ = arb(0)
                for c in range(175):
                    s2_ += Cm[i, c].abs_upper() ** 2
                csc = csc.max(s2_.sqrt())
            cop = arb(0)
            for i in range(223):
                for c in range(175):
                    cop += Cm[i, c].abs_upper() ** 2
            rec[f'E_{sp}'] = fup(e2.sqrt())
            rec[f'H_{sp}'] = fup(hv2.upper().max(arb(0)).sqrt()) if hv2.upper() > 0 else 0.0
            rec[f'UC_{sp}'] = fup(ucmax)
            rec[f'Csc_{sp}'] = fup(csc)
            rec[f'CHS_{sp}'] = fup(cop.sqrt())

        rec['time'] = round(time.time() - tk, 1)
        out.write(json.dumps(rec) + '\n')
        out.flush()
    out.write(json.dumps({'note': f'done {time.time() - t0:.1f}s'}) + '\n')


def acb_poly_eval(coefs, x):
    return mp.acb_poly(coefs)(x)        # wrapping-free evaluation (mp.acb_poly)


if __name__ == '__main__':
    main()
