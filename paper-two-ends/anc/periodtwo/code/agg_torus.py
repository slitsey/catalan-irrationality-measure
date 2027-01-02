"""Aggregate the torus pass: K2 envelopes, K3 lower bounds and windings, K6 high-input tests, ||M^-1|| (K7).
usage: agg_torus.py MODE out.json [neg] torus_*.jsonl ... [--refine fine_*.jsonl ...] [--refine2 finer_*.jsonl ...]
(exit 1 if any test fails; --refine2 arcs at 4 Nz first refine the --refine arcs at 2 Nz, which then refine the coarse;
 --refineF f files: arcs at f Nz refine the coarse arcs directly, f j + t for |t| <= f/2)
Refinement (one doubling): arcs of a run at 2 Nz.  A coarse arc j (half-width pi/Nz) is covered by the fine arcs
2j-1, 2j, 2j+1 (half-width pi/(2Nz) each; fine arc -1 is the conjugate of fine arc 1, same moduli); when all three are
present, the coarse arc's scalar bounds and envelopes are replaced by their max (upper) / min (lower).  Node values for
the windings stay those of the coarse run.  The output lists the arcs that fail any per-arc test ("failing_arcs").
MODE base: working torus (K2, K3, K6, ||M^-1||).
MODE envz / envx: enlarged torus of K7-H (|z| = 1.001 b, |xi| = 1) / (|z| = 1.001, |xi| = Delta): analyticity of U P
  and T P on the polydisc (images of the pivot symbols inside the working disks, radicand real parts > 0, pivots and
  own values zero-free: torus lower bound plus windings in z (envz only) and in xi at k = 0), and the maxima of the
  row envelopes (env{sp}_rows, env{sp}_TPHS, env{sp}_scal) which are passed to cert_agg.
MODE resz / resx: enlarged tori of K8 (A1 section 12): radicand real parts > 0, |a|, |w-1|, |rho| > 0 on the torus,
  and the outer bounds of the rows of F (< 1e16) and rho G (< 1e22).
Windings (K3, R4): for E, V, h, K_xi the winding in z at xi = 1 and the winding in xi at z = z_0 = 1.001 are 0;
for rho, d, ell the winding in z is 0; for A it is 1.  Each polygon edge between consecutive node values is
certified by: the distance from 0 to the chord exceeds the larger of the two cell-enclosure radii about the
node values (so the curve between the nodes stays in the convex hull of two discs missing 0)."""
import sys, json, math
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
from flint import acb, arb, fmpq, ctx
import tor

ctx.prec = 128

UPPER = {   # key: (bound, description)  -- quantity must be < bound
    'a_max': (1.1, '|a| < 1.1'), 'abs_w': (2.5, '|w| < 2.5'), 'abs_y': (6, '|y| < 6'),
    'rho_max': (1, '|rho| < 1'), 'd_max': (3, '|d| < 3'), 'ell_max': (2, '|ell| < 2'),
    'V_max': (8, 'sup|V| < 8'), 'E_max': (3, 'sup|E| < 3'), 'h_max': (3, 'sup|h| < 3'), 'B_max': (15, 'sup|B| < 15'),
    'K_max': (50, 'sup|K| < 50'),
    'v_max': (99, '||Z|| < 99 (v)'), 'e_max': (99, '||Z|| < 99 (e)'), 'H_max': (99, '||Z|| < 99 (H)'),
    'b_max': (99, '||Z|| < 99 (b)'), 'j_max': (99, '||Z|| < 99 (j)'), 'bdot_max': (99, '||Z|| < 99 (bdot)'),
    'rdot_max': (99, '||Z|| < 99 (rdot)'),
    'abs_uPp': (0.990, 'normalized P+ <= .990'), 'abs_uPm': (0.985, 'normalized P- <= .985'),
    'abs_x1pPp': (0.985, 'root symbol -P+ <= .985'), 'abs_x1pPm': (0.985, 'root symbol -P- <= .985'),
    'abs_x1maw': (0.985, 'root symbol aw <= .985'), 'abs_x1may': (0.985, 'root symbol ay <= .985'),
    'abs_x1mh': (0.985, 'root symbol h <= .985'), 'abs_xm1': (0.985, 'endpoint -1 <= .985'),
    'abs_xa': (0.985, 'endpoint a <= .985'), 'abs_xb': (0.92, 'beta coordinate < .92'),
    'abs_1mC_over_r': (0.985, '(1-C)/r <= .985 (w = 1 inside)'),
    'TQ_P0': (1 / 32, '||TQ|| <= 1/32 (DF)'), 'TQ_P1': (1 / 32, '||TQ|| <= 1/32 (D_ZG)'),
    'UQ_P0': (10, '||UQ|| <= 10 (DF)'), 'UQ_P1': (10, '||UQ|| <= 10 (D_ZG)'),
    'TQ_J0': (1 / 3, '||T(I-J)|| <= 1/3 (DF)'), 'TQ_J1': (1 / 3, '||T(I-J)|| <= 1/3 (D_ZG)'),
    'UQ_J0': (1e4, '||U(I-J)|| <= 1e4 (DF)'), 'UQ_J1': (1e4, '||U(I-J)|| <= 1e4 (D_ZG)'),
    'Minv_0': (5000, '||M^-1|| <= 5000 (DF)'), 'Minv_1': (5000, '||M^-1|| <= 5000 (D_ZG)'),
}
LOWER = {
    'a_min': (0.37, '|a| > .37'), 'r_min': (0.14, '|r| > .14'), 'R_min': (0.44, '|R| > .44'),
    'abs_w_minus_1': (0.025, 'min|w-1| > .025'), 'rho_min': (0.011, '|rho| > .011'),
    'd_min': (1e-6, '|d| > 1e-6'), 'ell_min': (1e-6, '|ell| > 1e-6'),
    'E_min': (1e-6, '|E| > 1e-6'), 'V_min': (1e-6, '|V| > 1e-6'), 'h_min': (1e-6, '|h| > 1e-6'),
    'Kxi_min': (1e-6, '|K_xi| > 1e-6'), 'Kp_m1_min': (1e-6, "|K'(-1)| > 1e-6"), 'Kp_a_min': (1e-6, "|K'(a)| > 1e-6"),
    'KdPp_min': (1e-6, "|K'(-P+)| > 1e-6"), 'KdPm_min': (1e-6, "|K'(-P-)| > 1e-6"), 'VPm_min': (1e-6, '|V(P-)| > 1e-6'),
    'Re_rad_1pPp': (0.10, 'Re(1+P+) > .10'), 'Re_rad_1pPm': (0.10, 'Re(1+P-) > .10'),
    'Re_rad_1maw': (0.10, 'Re(1-aw) > .10'), 'Re_rad_1may': (0.10, 'Re(1-ay) > .10'),
    'Re_rad_1mh': (0.10, 'Re(1-h) > .10'), 'Re_rad_1ma': (0.10, 'Re(1-a) > .10'),
    'Re_rad_1mbeta': (0.10, 'Re(1-beta) > .10'), 'Re_c_minus_absR': (0.0, 'Re c > |R| (root chart)'),
}


def ball(j):
    return acb(j[0], j[1]), arb(j[2])


def seg_lower(c1, c2):
    d = c2 - c1
    dd = (d * d.conjugate()).real
    base = c1.abs_lower().min(c2.abs_lower()).lower()
    if not (dd.lower() > 0):
        return base
    t = -(c1 * d.conjugate()).real / dd
    if t.lower() > 1 or t.upper() < 0:
        return base
    return ((c1.conjugate() * d).imag.abs_lower() / dd.sqrt().upper()).lower().min(base)


def winding(nodes, cells):
    """nodes: list of (centre acb, radius arb) at node points; cells: (centre, radius) enclosures of the cells."""
    tot = arb(0)
    if len(nodes) != len(cells):              # 31 Dec 22:26 guard: nodes and cells must be the same mesh
        return False, arb(0)
    good = True
    m = len(nodes)
    for i in range(m):
        i2 = (i + 1) % m
        c1 = nodes[i][0]; c2 = nodes[i2][0]
        if not (c1.abs_lower() > nodes[i][1]):
            good = False
            continue
        # cell enclosure radius measured from the node centre
        r1 = (cells[i][0] - c1).abs_upper() + cells[i][1] + nodes[i][1]
        r2 = (cells[i2][0] - c2).abs_upper() + cells[i2][1] + nodes[i2][1]
        if not (seg_lower(c1, c2) > r1.max(r2)):
            good = False
        tot += (c2 / c1).arg()
    return good, tot / (2 * arb.pi())


POS = 1e-12      # "nonzero" / "positive" tests on enlarged tori: certified lower bound above this
RAD_KEYS = ['Re_rad_1pPp', 'Re_rad_1pPm', 'Re_rad_1maw', 'Re_rad_1may', 'Re_rad_1mh', 'Re_rad_1ma', 'Re_rad_1mbeta',
            'Re_rad_1pPmB', 'Re_rad_1mayB']
# pivot symbols (K' or V must be zero-free there): image inside the working disk; other basis evaluation points: no
# pole of 1 - conj(b_i) u, |u| < 1/max|b_i| = 1.105 (audit addendum); the beta coordinate (derivative functional) < 1
ENV_UPPER = {k: (1.0, k + ' < 1 (pivot image inside the working disk)') for k in
             ('abs_uPm', 'abs_x1pPp', 'abs_x1pPm', 'abs_x1mh', 'abs_uPmB', 'abs_xPmB', 'abs_xb')}
ENV_UPPER.update({k: (1.105, k + ' < 1.105 (no basis pole)') for k in
                  ('abs_uPp', 'abs_x1maw', 'abs_x1may', 'abs_xm1', 'abs_xa', 'abs_xayB')})
ENV_LOWER = {k: (POS, k + ' > 0') for k in
             ('a_min', 'abs_w_minus_1', 'rho_min', 'ell_min', 'E_min', 'V_min', 'h_min', 'Kxi_min', 'KdPp_min',
              'KdPm_min', 'Kdh_min', 'VPm_min', 'KdPmB_min', 'VPmB_min', 'hB_min')}
ENV_LOWER.update({k: (POS, k + ' > 0') for k in RAD_KEYS})
RES_LOWER = {k: (POS, k + ' > 0') for k in ['a_min', 'abs_w_minus_1', 'rho_min'] + RAD_KEYS}


def main():
    mode, outp, paths = sys.argv[1], sys.argv[2], sys.argv[3:]
    assert mode in ('base', 'envz', 'envx', 'resz', 'resx')
    fine, fine2, direct = [], [], []
    xif = None
    if '--xi' in paths:                       # one-arc run at k = 0 on a finer (z, xi) mesh for the xi windings (C5, K3)
        i = paths.index('--xi')
        xif = paths[i + 1]
        paths = paths[:i] + paths[i + 2:]
    while '--refineF' in paths:               # --refineF f files... : arcs at f Nz applied directly to the coarse arcs
        i = paths.index('--refineF')
        j = next((t for t in range(i + 2, len(paths)) if paths[t].startswith('--')), len(paths))
        direct.append((int(paths[i + 1]), paths[i + 2:j]))
        paths = paths[:i] + paths[j:]
    if '--refine2' in paths:
        i = paths.index('--refine2')
        paths, fine2 = paths[:i], paths[i + 1:]
    if '--refine' in paths:
        i = paths.index('--refine')
        paths, fine = paths[:i], paths[i + 1:]
    negwind = bool(paths) and paths[0] == 'negwind'       # audit F4: winding negative control
    if negwind:
        paths = paths[1:]
    neg = bool(paths) and paths[0] == 'neg'
    if neg:
        paths = paths[1:]
    global UPPER, LOWER
    if mode.startswith('env'):
        UPPER, LOWER = dict(ENV_UPPER), dict(ENV_LOWER)
    elif mode.startswith('res'):
        UPPER, LOWER = {}, dict(RES_LOWER)
    if neg:                                  # negative controls: false claims that must fail
        if mode == 'base':
            for kk in ('TQ_P0', 'TQ_P1'):
                UPPER[kk] = (1e-9, UPPER[kk][1] + ' [NEGATIVE CONTROL: 1e-9]')
        else:
            LOWER['rho_min'] = (1.0, '|rho| > 1 [NEGATIVE CONTROL]')
    agg, arcs = tor.load(paths)
    arcs.sort(key=lambda d: d['k'])
    refined = []

    def refine_level(coarse, finer, f=2, nfine=None):
        """replace each coarse arc j by the combination of the finer arcs f j + t, |t| <= f/2 (their union covers the
        coarse arc), when all of them exist; arc indices beyond the half circle are mirrored (conjugation)."""
        fby = {a['k']: a for a in finer}
        done_ = []
        for a in coarse:
            j = a['k']
            idx = [f * j + t for t in range(-(f // 2), f // 2 + 1)]
            if nfine:
                idx = [abs(i_) if i_ <= nfine // 2 else nfine - i_ for i_ in idx]
            else:
                idx = [abs(i_) for i_ in idx]
            cover = [fby.get(i_) for i_ in idx]
            if any(c is None for c in cover):
                continue
            for key, v in list(a.items()):
                if key == 'k' or not isinstance(v, (int, float, list, dict)):
                    continue
                if isinstance(v, (int, float)):
                    low = key.endswith('_min') or key.startswith('Re_') or key == 'abs_w_minus_1'   # audit F1
                    vals = [c[key] for c in cover]
                    a[key] = min(vals) if low else max(vals)
                elif key.startswith('env') or key.startswith('res'):
                    if isinstance(v, dict):
                        a[key] = {kk: max(c[key][kk] for c in cover) for kk in v}
                    else:
                        a[key] = [max(c[key][ii] for c in cover) for ii in range(len(v))]
            done_.append(j)
        return done_
    if fine:
        _, farcs = tor.load(fine)
        if fine2:
            _, f2 = tor.load(fine2)
            res_f2 = refine_level(farcs, f2)
        refined = refine_level(arcs, farcs)
    Nz0 = None
    for line in open(paths[0]):
        dd = json.loads(line)
        if 'params' in dd:
            Nz0 = dd['params']['Nz']
            break
    windnodes = {}      # angle (Fraction of a turn) -> (level f, arc record) for the z windings (1 Jan 15:05)
    wref = set()        # coarse arcs whose node is replaced by fine arcs in the winding polygon
    from fractions import Fraction as Fr
    for f_, files_ in direct:
        _, darcs = tor.load(files_)
        done_f = refine_level(arcs, darcs, f_, f_ * Nz0)
        refined += done_f
        fb = {a_['k']: a_ for a_ in darcs}
        wref.update(done_f)
        for j in done_f:                      # the fine arcs of a refined coarse arc replace its node in the polygon
            for t_ in range(-(f_ // 2), f_ // 2 + 1):
                i_ = f_ * j + t_
                if 0 <= i_ <= f_ * Nz0 // 2 and i_ in fb:
                    windnodes[(Fr(i_, f_ * Nz0), f_)] = (f_, fb[i_])   # audit F2: every fine arc of every level kept
    if fine or direct:
        agg = {}
        for a in arcs:
            for key, v in a.items():
                if not isinstance(v, (int, float)) or key == 'k':
                    continue
                low = key.endswith('_min') or key.startswith('Re_') or key == 'abs_w_minus_1'   # audit F1
                agg[key] = v if key not in agg else (min(agg[key], v) if low else max(agg[key], v))
    res = {'n_arcs': len(arcs), 'files': paths, 'refine_files': fine, 'refine2_files': fine2,
           'refineF': [(f_, len(fl)) for f_, fl in direct], 'refined_arcs': sorted(set(refined))}
    failing = []
    for a in arcs:
        bad = [k for k, (b, _) in UPPER.items() if k in a and not a[k] < b] + \
              [k for k, (b, _) in LOWER.items() if k in a and not a[k] > b]
        if mode.startswith('env'):
            bad += [f'env{sp}_TPHS' for sp in (0, 1) if not a[f'env{sp}_TPHS'] < float('inf')]
        if mode.startswith('res'):
            bad += [f'res{t}' for t in 'FG' if not max(a[f'res{t}_rows'] + a[f'res{t}_scal']) < {'F': 1e16, 'G': 1e22}[t]]
        if bad:
            failing.append([a['k'], bad])
    res['failing_arcs'] = failing
    ok = True
    for k, (b, desc) in UPPER.items():
        v = agg.get(k)
        good = v is not None and v < b
        res[k] = {'value': v, 'bound': b, 'test': desc, 'pass': good}
        ok &= good
    for k, (b, desc) in LOWER.items():
        v = agg.get(k)
        good = v is not None and v > b
        res[k] = {'value': v, 'bound': b, 'test': desc, 'pass': good}
        ok &= good
    # windings in z along the full circle: arcs k = 0..Nz/2 recorded; the other half by conjugation (real data):
    # node value at conj z is the conjugate, so the winding over the full circle is twice the half-circle increment.
    Nz = None
    for line in open(paths[0]):
        d = json.loads(line)
        if 'params' in d:
            Nz = d['params']['Nz']
            break
    half = Nz // 2
    res['Nz'] = Nz
    have = {a['k'] for a in arcs}
    res['arcs_complete'] = all(k in have for k in range(half + 1))
    ok &= res['arcs_complete']
    byk = {a['k']: a for a in arcs}
    if mode.startswith('res'):
        # C5 on the K8 tori (MAPPING 31 Dec 22:32): the rows of F and rho G have no divisor that can vanish (every
        # division is a divided difference of a polynomial or is cleared by rho), so analyticity on the polydisc needs
        # only the predictor's analyticity (|z| <= 1.01101 < 1.022) and Re(radicands) > 0, which holds on the polydisc
        # by the minimum principle for the pluriharmonic Re once it holds on the torus (RES_LOWER); no windings.
        lim = {'F': 1e16, 'G': 1e22}
        for t in 'FG':
            mx = 0.0
            for a in arcs:
                for v in a[f'res{t}_rows'] + a[f'res{t}_scal']:
                    mx = max(mx, v)          # floats already rounded upward by torus.py
            good = mx < (1.0 if neg else lim[t])     # negative control: claim outer bound < 1
            res[f'outer_{t}'] = {'value': mx, 'bound': lim[t], 'pass': good}
            ok &= good
        res['all_pass'] = bool(ok)
        Path(outp).write_text(json.dumps(res, indent=1))
        print(json.dumps({k: (v['pass'] if isinstance(v, dict) and 'pass' in v else v) for k, v in res.items()}))
        sys.exit(0 if ok else 1)
    if mode.startswith('env'):
        for sp in (0, 1):
            for key in ('TPHS',):
                res[f'env{sp}_{key}_max'] = max(a[f'env{sp}_{key}'] for a in arcs)
            for rw in 'veHbj':
                res[f'env{sp}_row_{rw}_max'] = max(a[f'env{sp}_rows'][rw] for a in arcs)
            res[f'env{sp}_scal_max'] = [max(a[f'env{sp}_scal'][i] for a in arcs) for i in range(3)]
            res[f'env{sp}_rows_by_k'] = {str(a['k']): max(a[f'env{sp}_rows'].values()) for a in arcs}
    zlist = [] if mode == 'envx' else (
        [('E', 'wn', 'wc', 0), ('V', 'wn', 'wc', 0), ('h', 'wn', 'wc', 0), ('Kxi', 'wn', 'wc', 0),
         ('rho', 'wsn', 'wsc', 0), ('ell', 'wsn', 'wsc', 0)] if mode == 'envz' else
        [('E', 'wn', 'wc', 0), ('V', 'wn', 'wc', 0), ('h', 'wn', 'wc', 0), ('Kxi', 'wn', 'wc', 0),
         ('rho', 'wsn', 'wsc', 0), ('d', 'wsn', 'wsc', 0), ('ell', 'wsn', 'wsc', 0), ('A', 'wsn', 'wsc', 1)])
    # polygon of the z windings: the finest arcs available (coarse arc j covers angles [j - 1/2, j + 1/2]/Nz; its fine
    # arcs f j + t, |t| <= f/2, cover the same set, so consecutive arcs in angle order overlap and the chord test applies)
    from fractions import Fraction as Fr
    # arcs: (centre angle, half-width, record); coarse arcs only where not refined (audit F2: all fine arcs of all
    # levels, sorted by angle; consecutive arcs must overlap, asserted below)
    allarcs = [(ang, Fr(1, 2 * f_ * Nz0), a_) for (ang, f_), (_, a_) in windnodes.items()]
    allarcs += [(Fr(k, Nz), Fr(1, 2 * Nz), byk[k]) for k in range(half + 1) if k not in wref]
    # audit F2: a chain in angle order with explicit overlap: from the current arc take, among the arcs that overlap its
    # right end and reach beyond it, the finest (then the one reaching furthest); arcs of any level may bridge
    import bisect
    allarcs.sort(key=lambda t: (t[0] - t[1], t[1]))
    lefts = [t[0] - t[1] for t in allarcs]
    maxw = max(2 * t[1] for t in allarcs)
    chain = [min((t for t in allarcs if t[0] == 0), key=lambda t: t[1])]
    gaps_ = []
    end = Fr(1, 2)
    while chain[-1][0] < end:
        cur = chain[-1]
        right = cur[0] + cur[1]
        lo, hi = bisect.bisect_left(lefts, right - maxw), bisect.bisect_right(lefts, right)
        cand = [t for t in allarcs[lo:hi] if t[0] + t[1] > right or (t[0] == end and t is not cur)]
        if not cand:
            nxt = min((t for t in allarcs[hi:]), key=lambda t: t[0] - t[1])
            gaps_.append((float(cur[0]) * 360, float(nxt[0]) * 360))
        else:
            nxt = min(cand, key=lambda t: (t[1], -(t[0] + t[1])))
        chain.append(nxt)
    for a, b in zip(chain, chain[1:]):                       # assertion: consecutive arcs overlap
        if b[0] - a[0] > a[1] + b[1]:
            gaps_.append((float(a[0]) * 360, float(b[0]) * 360))
    allarcs = chain
    res['z_winding_nodes'] = len(allarcs)
    res['z_winding_overlap'] = {'gaps': gaps_[:20], 'n_gaps': len(gaps_), 'pass': not gaps_ and allarcs[0][0] == 0
                                and allarcs[-1][0] == Fr(1, 2)}
    ok &= res['z_winding_overlap']['pass']
    if negwind:                     # false claims: A has winding 1 (claim 0), E has winding 0 (claim 1); must fail
        zlist = [(nm, sn, sc, (0 if nm == 'A' else 1 if nm == 'E' else t)) for nm, sn, sc, t in zlist]
        res['negwind'] = True
    for nm, src_n, src_c, target in zlist:
        seqa = [t[2] for t in allarcs]
        nodes = [ball(a_[src_n][nm]) for a_ in seqa]
        cells = [ball(a_[src_c][nm]) for a_ in seqa]
        hh = len(nodes) - 1
        # full circle: append conjugates of the interior nodes in reverse (the node at conj(z) is conj of the node value)
        nodes += [(c.conjugate(), r) for c, r in nodes[hh - 1:0:-1]]
        cells += [(c.conjugate(), r) for c, r in cells[hh - 1:0:-1]]
        good, wn = winding(nodes, cells)
        w = float(wn.mid())
        passed = good and bool((wn - target).abs_upper() < arb(fmpq(1, 4)))
        res[f'winding_z_{nm}'] = {'value': w, 'target': target, 'chords_ok': good, 'pass': passed}
        ok &= passed
    a0 = byk[0]
    if xif:
        px = next(json.loads(l)['params'] for l in open(xif) if '"params"' in l)
        pc = next(json.loads(l)['params'] for l in open(paths[0]) if '"params"' in l)
        same = all(str(px[k_]) == str(pc[k_]) for k_ in ('n', 'rz', 'rx', 'env', 'res', 'shape', 'spec')) and px['Nx'] >= pc['n'] and px['k0'] == 0
        res['xi_winding_file'] = {'file': xif, 'Nz': px['Nz'], 'Nx': px['Nx'], 'params_match': same}
        ok &= same
        a0 = next(d for d in (json.loads(l) for l in open(xif)) if d.get('k') == 0)
    for nm in ('E', 'V', 'h', 'Kxi'):
        nodes = [ball(x) for x in a0['xi_nodes'][nm]]
        cells = [ball(x) for x in a0['xi_cells'][nm]]
        good, wn = winding(nodes, cells)
        w = float(wn.mid())
        passed = good and bool(wn.abs_upper() < arb(fmpq(1, 4)))
        res[f'winding_xi_{nm}'] = {'value': w, 'target': 0, 'chords_ok': good, 'pass': passed}
        ok &= passed
    res['all_pass'] = bool(ok)
    Path(outp).write_text(json.dumps(res, indent=1))
    print(json.dumps({k: (v['pass'] if isinstance(v, dict) and 'pass' in v else v) for k, v in res.items()}))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
