"""Final aggregation of the certificate (hybrid hypothesis list, MAPPING.md): K7-H (finite inputs with the A1
section 11 transfers (3), (4), master inequalities), K8 (residuals with the A1 section 12 outer bounds), with
K2/K3/K6 (agg_torus base), K4 (contour), K5 (match), and the enlarged-torus aggregates (agg_torus envz/envx/resz/resx).
Arb arithmetic on the recorded outward-rounded bounds.
usage: cert_agg.py config.json out.json [neg]     (exit 1 if anything fails; neg: negative control claiming the
       contraction eta < 0.3 for the certified numbers, which must fail)
config keys: torus_agg, contour, match, shape, spec (predictor files), env_z, env_x, res_z, res_x (agg_torus outputs), resF (list), resG (list),
             inv (list of inv_check outputs), cfit (inv_fit memmap .npy of C coefficients, shape (Kc, 2, 223, 175)),
             b_inv, delta_x, n_x (C1, C2), b_res_z, b_res_x (C3), as exact decimal strings.
"""
import sys, json, math, glob
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
from flint import arb, fmpq, ctx

ctx.prec = 96
NEG = False


def A(x):
    return arb(x)


def sec_up(D, N):
    return (1 / (arb.pi() * D / (2 * N)).cos()).upper()


def main():
    cfg = json.loads(Path(sys.argv[1]).read_text())
    global NEG
    NEG = len(sys.argv) > 3 and sys.argv[3] == 'neg'
    outp = sys.argv[2]
    R = {}
    ok = True

    def rec(name, value, bound, cond, note=''):
        nonlocal ok
        R[name] = {'value': value, 'bound': bound, 'pass': bool(cond), 'note': note}
        ok = ok and bool(cond)
    T = json.loads(Path(cfg['torus_agg']).read_text())
    C4 = json.loads(Path(cfg['contour']).read_text())
    C5 = json.loads(Path(cfg['match']).read_text())
    rec('K2_K3_K6_torus', T['all_pass'], True, T['all_pass'])
    rec('K4_contour', C4['all_ok'], True, C4['all_ok'])
    rec('K9_ball_bounds_from_K2', T['all_pass'], True, T['all_pass'],
        'A1 section 08: ||F|| < 1e6, ||G|| < 1e11 on the balls follow analytically from the K2 envelopes and K3 tests')
    import numpy as np
    for key in ('shape', 'spec'):
        sh = np.load(cfg[key], mmap_mode='r').shape
        rec(f'K1_degrees_{key}', list(sh[:2]), [3203, 4096], sh[0] == 5 * 640 + 3 and sh[1] <= 6144,
            'series = 5n+3 with n = 640 <= 896 spatial coefficients; parameter coefficients <= 6144')
    csh = np.load(cfg['cfit'], mmap_mode='r').shape
    rec('K1_C_shape', list(csh), [3072, 2, 223, 175], tuple(csh) == (3072, 2, 223, 175), 'degree <= 3071, 223 x 175')
    rec('K5_match', C5['all_ok'], True, C5['all_ok'])
    import mp
    dec = lambda key: arb(mp.dec(str(cfg[key])))
    EZ, EX, RZ, RX = (json.loads(Path(cfg[k]).read_text()) for k in ('env_z', 'env_x', 'res_z', 'res_x'))
    for nm, J in (('envz', EZ), ('envx', EX), ('resz', RZ), ('resx', RX)):
        rec(f'C5_analyticity_{nm}', J['all_pass'], True, J['all_pass'], 'enlarged-torus tests of agg_torus ' + nm)

    def fin(x):
        return float(x.mid()) if x.is_finite() else 'inf'
    # ---------------- K8 (A1 section 12 outer bounds) ----------------
    def node_max(files):
        """max node bound and the node angles k/Nz (exact fractions) over the files (each file header gives Nz)."""
        m, angles = arb(0), []
        for f in files:
            Nzf = None
            for line in open(f):
                if line.startswith('#'):
                    if 'params' in line:
                        Nzf = int(line.split('Nz=')[1].split()[0])
                    continue
                p = line.split()
                if p[-1] != 'ok':
                    m = m.max(A(float('inf')))
                for x in p[1:9]:
                    m = m.max(A(float(x)))
                angles.append(fmpq(int(p[0]), Nzf))
        return m, angles
    bz, bx = dec('b_res_z'), dec('b_res_x')
    for nm, files, key, (Dz, Nz, Dx, Nx), (mtol, dtol, final, Kreq) in (
            ('F', cfg['resF'], 'outer_F', (15360, 16384, 1500, 1536), (2e-53, 1e-55, 1e-51, 1e16)),
            ('rhoG', cfg['resG'], 'outer_G', (8100, 8192, 1000, 1024), (2e-29, 1e-29, 1e-27, 1e22))):
        # option B (MAPPING 31 Dec 22:13): z-ratio 1.01, z meshes doubled; nodes = old grid + odd nodes of the new grid
        # A1 section 12 with ratios (1.02, 1.12); meshes (MAPPING, 31 Dec 17:30): F z (7680, 8192), xi (1500, 1536);
        # rho G z (4000, 4096), xi (1000, 1024).  The errors K b^-D/(b-1) use the certified outer bounds K; the
        # decisive inequality is the nested sup bound (< 1e-51, < 1e-27); the E tolerances are bookkeeping.
        m, angles = node_max(sum((glob.glob(f) for f in files), []))
        want = [fmpq(j, Nz) for j in range(Nz // 2 + 1)]
        cover = len(angles) == len(want) and sorted(angles) == want      # exactly the half-circle node set, no duplicate
        rec(f'K8_{nm}_nodes_cover', len(angles), Nz // 2 + 1, cover, 'node angles k/Nz of all files = {j/Nz : 0 <= j <= Nz/2}')
        Kz, Kx = A(RZ[key]['value']), A(RX[key]['value'])
        rec(f'K8_{nm}_outer_z', fin(Kz), Kreq, Kz < A(Kreq), f'|z| = 1.001*{cfg["b_res_z"]}, |xi| = 1')
        rec(f'K8_{nm}_outer_x', fin(Kx), Kreq, Kx < A(Kreq), f'|z| = 1.001, |xi| = {cfg["b_res_x"]}')
        Ez = (Kz * bz ** (-Dz) / (bz - 1)).upper()
        Ex = (Kx * bx ** (-Dx) / (bx - 1)).upper()
        rec(f'K8_{nm}_E_z', fin(Ez), dtol, Ez <= A(dtol))
        rec(f'K8_{nm}_E_x', fin(Ex), dtol, Ex <= A(dtol))
        rec(f'K8_{nm}_node_modulus', fin(m), mtol, m <= A(mtol))
        Lz, Lx = sec_up(Dz, Nz), sec_up(Dx, Nx)
        bound = (Lz * Lx * m + Lz * (1 + Lx) * Ex + (1 + Lz) * Ez).upper()
        rec(f'K8_{nm}_sup_bound', fin(bound), final, bound < A(final), f'L_z={float(Lz.mid()):.4f}, L_x={float(Lx.mid()):.4f}')
        if nm == 'rhoG':
            rho_min = A(T['rho_min']['value'])
            G = (bound / rho_min).upper()
            rec('K8_G_sup_bound', fin(G), 1e-25, G < A(1e-25), '||G|| <= ||rho G|| / min|rho|')
    # ---------------- K7-H ----------------
    nodes = []
    for f in sum((glob.glob(f) for f in cfg['inv']), []):
        for line in open(f):
            d = json.loads(line)
            if 'k' in d:
                nodes.append(d)
    # UC supplement (MAPPING 1 Jan 15:10): node UC from the five-row check (inv_uc.py) where the envelope bound is too big
    ucs = {}
    for f in sum((glob.glob(f) for f in cfg.get('inv_uc', [])), []):
        for line in open(f):
            d = json.loads(line)
            if 'k' in d:
                ucs[d['k']] = d
    for d in nodes:
        if d['k'] in ucs:
            for s_ in (0, 1):
                if f'UC_{s_}' not in d:
                    d[f'UC_{s_}'] = ucs[d['k']][f'UC_{s_}']
    rec('K7_nodes_cover', len(nodes), 2049, sorted(d['k'] for d in nodes) == list(range(2049)), 'k = 0..2048 of the 4096 grid, each once')
    import numpy as np
    b, Dl, nx = dec('b_inv'), dec('delta_x'), int(cfg['n_x'])
    L = sec_up(3456, 4096)
    Lc = sec_up(3071, 4096)
    Cc = np.load(cfg['cfit'], mmap_mode='r')
    # ||C||_HS on |z| = 1.001 b from the exact dyadic raw coefficients (of z^a): sum_a ||C_a||_F (1.001 b)^a (float sums of squares of
    # dyadics enlarged by 1e-9 relative, far above the accumulated rounding of 78050-term sums)
    Cout = {}
    for sp in (0, 1):
        tot, bp = arb(0), arb(1)
        for a in range(Cc.shape[0]):
            ss = float(np.sum(np.square(Cc[a, sp], dtype=np.float64)))
            tot += (arb(ss) * (1 + arb(fmpq(1, 10 ** 9)))).sqrt() * bp
            bp = bp * b * arb(fmpq(1001, 1000))
        Cout[sp] = tot.upper()
    NZX = None
    envx_rows = {}
    for sp in (0, 1):
        envx_rows[sp] = {int(k): A(v) for k, v in EX[f'env{sp}_rows_by_k'].items()}
    NZX = EX.get('Nz') or max(envx_rows[0]) * 2
    worst = {}
    for s in (0, 1):
        tag = 'DF' if s == 0 else 'DZG'
        mx = {'E': arb(0), 'H': arb(0), 'UC': arb(0), 'Csc': arb(0), 'eH': arb(0), 'eS': arb(0)}
        for d in nodes:
            k = d['k']
            nxk = int(d.get('Ms', nx))        # spatial samples used at this node (800 before 31 Dec 17:40, then 640)
            j0 = (k * NZX) // 4096            # the envelope arcs around node k (angle 2 pi k/4096); three arcs cover it
            env = arb(0)
            for j in (j0 - 1, j0, j0 + 1):
                jj = abs(j) if j <= NZX // 2 else NZX - j
                env = env.max(envx_rows[s][jj])
            Kx = env * A(d[f'CHS_{s}'])
            eH = (2 * Kx / (Dl ** nxk - 1)).upper()
            eS = (2 * Kx * Dl ** (-nxk) / (1 - Dl ** (-2)).sqrt()).upper()
            mx['eH'] = mx['eH'].max(eH); mx['eS'] = mx['eS'].max(eS)
            mx['E'] = mx['E'].max(A(d[f'E_{s}']) + arb(2).sqrt() * eH)
            mx['H'] = mx['H'].max(A(d[f'H_{s}']) + arb(2).sqrt() * eH)
            # ||UC||_{2->inf} on the working circle <= (row envelope of U P on |xi| = 1.04, maximum principle) x
            # ||C(z_k)||_HS; the node value (with its alias error) where computed, whichever is smaller
            ucb = Kx
            if f'UC_{s}' in d:
                ucb = ucb.min(A(d[f'UC_{s}']) + eS)
            mx['UC'] = mx['UC'].max(ucb)
            mx['Csc'] = mx['Csc'].max(A(d[f'Csc_{s}']))
        rec(f'K7H_{tag}_alias_H2_per_row', fin(mx['eH']), 0.0037, mx['eH'] <= A(0.0037), f'Delta={cfg["delta_x"]}, n={nx}')
        rec(f'K7H_{tag}_alias_sup', fin(mx['eS']), 0.018, mx['eS'] <= A(0.018))
        rec(f'K7_{tag}_node_Edef', fin(mx['E']), 0.0405, mx['E'] <= A(0.0405))
        rec(f'K7_{tag}_node_Hout', fin(mx['H']), 1.8, mx['H'] <= A(1.8))
        rec(f'K7_{tag}_node_UC', fin(mx['UC']), 90000, mx['UC'] <= A(90000))
        rec(f'K7_{tag}_node_Cscal', fin(mx['Csc']), 90000, mx['Csc'] <= A(90000))
        TPHS = A(EZ[f'env{s}_TPHS_max'])
        rowmax = arb(0)
        for rw in 'veHbj':
            rowmax = rowmax.max(A(EZ[f'env{s}_row_{rw}_max']))
        Ko = {'E': arb(175).sqrt() + (1 + TPHS) * Cout[s], 'H': TPHS * Cout[s], 'UC': rowmax * Cout[s], 'Csc': Cout[s]}
        Ez = {q: (v * b ** (-3456) / (b - 1)).upper() for q, v in Ko.items()}
        for q in Ko:
            rec(f'K7H_{tag}_outer_{q}', fin(Ko[q]), None, Ko[q].is_finite(), f'b={cfg["b_inv"]}')
            rec(f'K7H_{tag}_Ez_{q}', fin(Ez[q]), 0.001, Ez[q] <= A(0.001))
        e = L * mx['E'] + (1 + L) * Ez['E']
        h = L * mx['H'] + (1 + L) * Ez['H']
        uc = L * mx['UC'] + (1 + L) * Ez['UC']
        csc = Lc * mx['Csc']
        rec(f'K7_{tag}_disk_E', fin(e), 0.174, e <= A(0.174))
        rec(f'K7_{tag}_disk_H', fin(h), 7.57, h <= A(7.57))
        rec(f'K7_{tag}_disk_UC', fin(uc), 380000, uc <= A(380000))
        rec(f'K7_{tag}_disk_Cscal', fin(csc), 380000, csc <= A(380000))
        k_ = A(T[f'TQ_P{s}']['value']); b_ = A(T[f'TQ_J{s}']['value'])
        u_ = A(T[f'UQ_P{s}']['value']); v0 = A(T[f'UQ_J{s}']['value']); m_ = A(T[f'Minv_{s}']['value'])
        eta = ((e + k_ * h) ** 2 + b_ ** 2).sqrt()
        c0 = uc.max(csc)
        D2 = (m_ + (1 + arb(3).sqrt() * m_) * ((c0 + u_ * h) ** 2 + v0 ** 2).sqrt() / (1 - eta)) if eta < 1 else arb('inf')
        eta_bound = arb(fmpq(1, 100)) if NEG else arb(1)      # negative control (1 Jan 15:39): eta < .01, false for both (certified .275, .052)
        rec(f'K7_{tag}_eta_certified', fin(eta), float(eta_bound.mid()), eta < eta_bound)
        rec(f'K7_{tag}_Dinv_certified', fin(D2), 1e10, D2 <= A(1e10))
    # table arithmetic of A3 §4 (the budgets themselves)
    et = A(fmpq(174, 1000)) + A(fmpq(757, 100)) / 32
    eta_t = (A(fmpq(411, 1000)) ** 2 + A(1) / 9).sqrt()
    rec('A3_table_e_plus_kh', float(et.mid()), 0.411, et < A(fmpq(411, 1000)))
    rec('A3_table_eta', float(eta_t.mid()), 0.53, eta_t < A(fmpq(53, 100)))
    D2t = 5000 + (1 + arb(3).sqrt() * 5000) * ((380000 + 10 * A(fmpq(757, 100))) ** 2 + A(10000) ** 2).sqrt() / (1 - A(fmpq(53, 100)))
    rec('A3_table_Dinv', float(D2t.mid()), 1e10, D2t < A(1e10))
    # negative control on the master inequality: the claim eta <= 0.3 with the table budgets must fail
    R['negative_control_eta_le_0.3_table'] = {'value': float(eta_t.mid()), 'claimed_bound': 0.3, 'fails_as_expected': not bool(eta_t <= A(fmpq(3, 10)))}
    R['all_pass'] = bool(ok)
    Path(outp).write_text(json.dumps(R, indent=1))
    for k, v in R.items():
        print(k, v)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
