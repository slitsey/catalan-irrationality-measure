"""K4 (A1 §05, H4): the scale polynomial, the design point and the two angular comparisons for S^ = A d^/rho^.

usage: contour.py shape.npy n N out.json
Cells: discs about z_k = exp(2 pi i k/N) of radius Dl = pi/N + 1e-6 + pi/N*1e-6 (they cover the annular sectors
1-1e-6 <= |z| <= 1+1e-6), and for the zero test of A discs about 1.0005 exp(2 pi i k/N) covering .999999 <= |z| <= 1.001.
On a disc of radius D about c, f^(m) is enclosed by sum_{i<=5-m} f^(m+i)(c) D^i/i! + sup|f^(6)| D^(6-m)/(6-m)!, with the
centre derivatives from exact-input DFTs (length N >= degree + 1, no aliasing) and sup|f^(6)| from absolute sums.
Checks (exit 1 on failure): |A| > 0 on the annulus and winding 1 on |z| = 1.001; |A(z0)-a_c| < 3e-7, |A'(z0)| > 1.5,
sup_{|z-z0|<=1e-6}|A''| < 40; |S^| > .9858 on cells at angular distance >= .01 from both design angles; on the others
d^2|S^|^2/dtheta^2 > 5 and |S^'|, |S^''| < 200; sup |S^| <= 4 on |z| = 1.001.
"""
import sys, json, math, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
from flint import acb, arb, fmpq, fmpz, ctx
import mp
from pred import Pred, SHIFT


def fl(x):
    return float(x.mid())


def ub(x):
    return x.abs_upper().upper()


def lb(x):
    return x.abs_lower().lower()


def disk(c, r):
    return c + acb(arb(0, r), arb(0, r))


def derivs_at_roots(coefs, N, rad, M=6):
    """f^(m)(rad*w^k) for m < M, k < N; coefs exact (arb list).  Returns list over m of lists over k."""
    out = []
    for m in range(M):
        seq = []
        for a in range(m, len(coefs)):
            f = arb(1)
            for t in range(m):
                f *= (a - t)
            seq.append(acb(coefs[a] * f * arb(rad) ** (a - m)))
        seq += [acb(0)] * (N - len(seq))
        vals = acb.dft(seq, True)
        out.append([v * N for v in vals])
    return out


def sup_deriv(coefs, m, R):
    """sum_a a(a-1)...(a-m+1) |c_a| R^(a-m) >= sup_{|z|<=R} |f^(m)|."""
    s = arb(0)
    for a in range(m, len(coefs)):
        f = arb(1)
        for t in range(m):
            f *= (a - t)
        s += abs(coefs[a]) * f * arb(R) ** (a - m)
    return s.upper()


def cell_encl(D_list, k, Dl, rem6):
    """enclosures of f, f', f'' on the disc of radius Dl about the k-th centre."""
    Db = disk(acb(0), Dl)
    res = []
    fact = [1, 1, 2, 6, 24, 120, 720]
    for m in range(3):
        v = acb(0)
        p = acb(1)
        for i in range(0, 6 - m):
            v += D_list[m + i][k] * p / fact[i]
            p = p * Db
        v = disk(v, (rem6 * Dl ** (6 - m) / fact[6 - m]).upper())
        res.append(v)
    return res


def main():
    shp, n, N, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    NEG = len(sys.argv) > 5 and sys.argv[5] == 'neg'     # negative control: a false claim (perturbed design angle)
    ctx.prec = 128
    t0 = time.time()
    P = Pred(shp)
    Acoef = [arb(q) for q in mp.A_Q]
    dcoef = P.coefs(5 * n + 1)
    rcoef = P.coefs(5 * n + 2)
    res = {'params': dict(shape=shp, n=n, N=N, prec=ctx.prec)}
    ok = True
    # ---- design point tests ----
    th0 = arb(fmpq(-2473282, 10 ** 7)) + (arb(fmpq(1, 10 ** 3)) if NEG else 0)
    z0 = acb(0, th0).exp()
    ac = acb(arb(mp.dec('.612446284766661')), arb(mp.dec('-.267121142507579')))
    from flint import acb_poly
    Ap = acb_poly([acb(c) for c in Acoef])
    dA = Ap.derivative(); ddA = dA.derivative()
    s3 = sup_deriv(Acoef, 3, arb(1) + arb(fmpq(1, 10 ** 5)))
    t1 = ub(Ap(z0) - ac); t2 = lb(dA(z0)); t3 = (ub(ddA(z0)) + s3 * arb(fmpq(1, 10 ** 6))).upper()
    res['A_z0_minus_ac'] = fl(t1); res['absAprime_z0'] = fl(t2); res['supAsecond'] = fl(t3)
    g = (t1 < arb(fmpq(3, 10 ** 7))) and (t2 > arb(fmpq(3, 2))) and (t3 < 40)
    res['design_point_ok'] = bool(g); ok &= g
    # ---- A has no zero on the annulus, winding 1 on |z| = 1.001 ----
    rc = arb(fmpq(10005, 10000))
    DA = derivs_at_roots(Acoef, N, rc)
    DlA = (arb.pi() / N * rc + arb(fmpq(5, 10000)) + arb(fmpq(1, 10 ** 6)) + arb.pi() / N * arb(fmpq(1, 10 ** 6))).upper()
    remA = sup_deriv(Acoef, 6, rc + DlA)
    minA = arb('inf')
    for k in range(N):
        v = cell_encl(DA, k, DlA, remA)[0]
        minA = minA.min(lb(v))
    res['min_absA_annulus'] = fl(minA)
    g = bool(minA > 0); ok &= g
    r1 = arb(fmpq(1001, 1000))
    DA1 = derivs_at_roots(Acoef, N, r1)
    Dl1 = (arb.pi() / N * r1 * (1 + arb(fmpq(1, 10 ** 6)))).upper()
    remA1 = sup_deriv(Acoef, 6, r1 + Dl1)
    wind = arb(0)
    hull_ok = True
    for k in range(N):
        k2 = (k + 1) % N
        c1, c2 = DA1[0][k], DA1[0][k2]
        b1 = ub(cell_encl(DA1, k, Dl1, remA1)[0] - c1); b2 = ub(cell_encl(DA1, k2, Dl1, remA1)[0] - c2)
        # distance from 0 to segment [c1, c2] must exceed max(b1, b2)
        dseg = seg_dist(c1, c2)
        if not (dseg > b1.max(b2)):
            hull_ok = False
        wind += (c2 / c1).arg()
    wn = wind / (2 * arb.pi())
    res['A_winding_1001'] = fl(wn); res['A_winding_hull_ok'] = hull_ok
    g = hull_ok and bool((wn - 1).abs_upper() < arb(fmpq(1, 4))); ok &= g
    res['A_zero_count_ok'] = bool(g and minA > 0)
    # ---- sup |S^| <= 4 on |z| = 1.001 (needed first: Cauchy bounds below) ----
    Dd1 = derivs_at_roots(dcoef, N, r1); Dr1 = derivs_at_roots(rcoef, N, r1)
    rd1, rr1 = sup_deriv(dcoef, 6, r1 + Dl1), sup_deriv(rcoef, 6, r1 + Dl1)
    smax = arb(0)
    for k in range(N):
        A0 = cell_encl(DA1, k, Dl1, remA1)[0]; d0 = cell_encl(Dd1, k, Dl1, rd1)[0]; p0 = cell_encl(Dr1, k, Dl1, rr1)[0]
        smax = smax.max(ub(A0 * d0 / p0))
    res['sup_absS_1001'] = fl(smax)
    g = bool(smax <= 4); ok &= g
    # ---- S^ = A d/rho on the thin annulus: local jets of S at the centres (series arithmetic, tiny radii),
    # cell enclosures of S^(m) by the Taylor polynomial of degree J plus the Cauchy tail with sup|S| <= 4 on the
    # disc |z| <= 1.001 (S holomorphic there: rho^ zero-free by K3) ----
    J = 10
    one = arb(1)
    Dl = (arb.pi() / N + arb(fmpq(1, 10 ** 6)) + arb.pi() / N * arb(fmpq(1, 10 ** 6))).upper()
    rho0 = (r1 - one - arb(fmpq(1, 10 ** 6)) - Dl).lower()
    DAu = derivs_at_roots(Acoef, N, one, J + 1)
    Dd = derivs_at_roots(dcoef, N, one, J + 1)
    Dr = derivs_at_roots(rcoef, N, one, J + 1)
    fact = [arb(math.factorial(j)) for j in range(J + 2)]

    def tail(m):
        t, i = arb(0), J - m + 1
        while True:
            term = 4 * arb(math.comb(i + m, m)) * Dl ** i / rho0 ** (i + m)
            t += term
            if term.upper() < arb(10) ** (-30) and i > J + 20:
                break
            i += 1
        return t.upper()
    tails = [tail(m) for m in range(3)]
    Db = disk(acb(0), Dl)
    thd = arb(fmpq(2473282, 10 ** 7)) + (arb(fmpq(3, 100)) if NEG else 0)
    far_min = arb('inf'); near_curv = arb('inf'); near_d1 = arb(0); near_d2 = arb(0)
    nfar = nnear = 0
    h = 2 * arb.pi() / N
    g_node, G2, S1max = [], [], []
    near_flag, inner_flag = [], []
    from flint import acb_series
    for k in range(N):
        sa_ = acb_series([DAu[j][k] / fact[j] for j in range(J + 1)], prec=J + 1)
        sd_ = acb_series([Dd[j][k] / fact[j] for j in range(J + 1)], prec=J + 1)
        sr_ = acb_series([Dr[j][k] / fact[j] for j in range(J + 1)], prec=J + 1)
        sS = (sa_ * sd_ / sr_).coeffs()
        sS += [acb(0)] * (J + 1 - len(sS))
        enc = []
        for m in range(3):
            v = acb(0); pw = acb(1)
            for j in range(m, J + 1):
                v += sS[j] * math.comb(j, m) * pw
                pw = pw * Db
            enc.append(disk(v, tails[m]) * fact[m])
        S0, S1, S2 = enc
        z = disk(acb(arb(fmpq(2 * k, N))).exp_pi_i(), Dl)
        zS1 = z * S1
        gpp = 2 * (zS1 * zS1.conjugate() - ((zS1 + z * z * S2) * S0.conjugate())).real
        g_node.append((sS[0] * sS[0].conjugate()).real)
        G2.append(gpp.abs_upper().upper())
        S1max.append(ub(S1))
        th = arb(fmpq(2 * k, N)) * arb.pi()
        if k > N // 2:
            th = th - 2 * arb.pi()
        half = arb.pi() / N
        dist = ((th.abs_lower() - thd).abs_lower() - half)       # lower bound of the cell's angular distance
        distu = (th.abs_upper() - thd).abs_upper() + half        # upper bound
        inner_flag.append(bool(distu.upper() < arb(fmpq(1, 100))))
        if dist.lower() >= arb(fmpq(1, 100)):
            near_flag.append(False)
        else:
            near_flag.append(True)
            nnear += 1
            near_curv = near_curv.min(gpp.lower())
            near_d1 = near_d1.max(ub(S1)); near_d2 = near_d2.max(ub(S2))
    for k in range(N):
        k2 = (k + 1) % N
        if inner_flag[k] and inner_flag[k2]:
            continue
        nfar += 1
        gmin = g_node[k].lower().min(g_node[k2].lower()) - h * h / 8 * G2[k].max(G2[k2])
        smin = gmin.lower().sqrt() - arb(fmpq(1, 10 ** 6)) * (1 + arb(fmpq(1, 10 ** 6))) * S1max[k].max(S1max[k2])
        far_min = far_min.min(smin.lower())
    res['far_cells'] = nfar; res['near_cells'] = nnear
    res['far_min_absS'] = fl(far_min); res['near_min_curv'] = fl(near_curv)
    res['near_max_absS1'] = fl(near_d1); res['near_max_absS2'] = fl(near_d2)
    g = bool(far_min > arb(fmpq(9858, 10000))) and bool(near_curv > 5) and bool(near_d1 < 200) and bool(near_d2 < 200)
    res['angular_ok'] = g; ok &= g
    res['all_ok'] = bool(ok)
    res['time'] = round(time.time() - t0, 1)
    Path(outp).write_text(json.dumps(res, indent=1))
    print(json.dumps(res))
    sys.exit(0 if ok else 1)


def seg_dist(c1, c2):
    """lower bound of the distance from 0 to the segment [c1, c2] (acb balls)."""
    d = c2 - c1
    dd = (d * d.conjugate()).real
    t = -(c1 * d.conjugate()).real / dd
    tl = t.lower()
    if not (dd.lower() > 0):
        return c1.abs_lower().min(c2.abs_lower()).lower()
    if tl > 1 or t.upper() < 0:
        return c1.abs_lower().min(c2.abs_lower()).lower()
    # perpendicular distance |Im(conj(c1) d)| / |d|
    return ((c1.conjugate() * d).imag.abs_lower() / dd.sqrt().upper()).lower().min(c1.abs_lower().min(c2.abs_lower()).lower())


if __name__ == '__main__':
    main()
