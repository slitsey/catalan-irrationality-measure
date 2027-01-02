"""K8 node part: rigorous ball evaluation of the residual rows at the mesh nodes.
usage: res_check.py F|G Nz Nx k0 k1 shape.npy spec.npy n out.txt thr_num thr_den prec [nv_shape nv_spec nvstep [kstep]]
(kstep 2 with odd k0: the odd nodes only, option B 31 Dec)
(The node modulus m of the nested transfer; the outer bounds of A1 section 12 come from torus.py env mode.)
  F: tests |F rows| at z_k = 1.001 exp(2 pi i k/Nz), xi_m = exp(2 pi i m/Nx), and the 3 scalar rows.
  G: tests |rho * G rows| likewise (spectral tuple at the shape predictor).
Writes per-node upper bounds; exits 1 if any node bound is not certified < thr = thr_num/thr_den."""
import sys, time, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mp
from pred import Pred, node_weights, eval_at_nodes
from flint import acb, arb, fmpq, ctx


def fup(b):
    import math
    v = float(b.upper().mid())
    return repr(math.nextafter(math.nextafter(v, math.inf), math.inf))


def ub(x):
    """rigorous exact upper bound (arb, zero radius) of |x| for acb x."""
    return x.abs_upper().upper()


def main():
    which, Nz, Nx, k0, k1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    shp, spc, n, outp = sys.argv[6], sys.argv[7], int(sys.argv[8]), sys.argv[9]
    thr = arb(fmpq(int(sys.argv[10]), int(sys.argv[11])))
    prec = int(sys.argv[12])
    ctx.prec = prec
    t0 = time.time()
    f = open(outp, 'w')
    f.write(f'# res_check params which={which} Nz={Nz} Nx={Nx} k0={k0} k1={k1} kstep={sys.argv[16] if len(sys.argv) > 16 else 1} n={n} thr={sys.argv[10]}/{sys.argv[11]} prec={prec} shape={shp} spec={spc}\n')
    rad = arb(fmpq(1001, 1000))
    kstep = int(sys.argv[16]) if len(sys.argv) > 16 else 1
    ks = list(range(k0, k1, kstep))
    zs = [acb(rad) * acb(arb(fmpq(2 * k, Nz))).exp_pi_i() for k in ks]
    PX = Pred(shp)
    if len(sys.argv) > 15:      # precomputed node values (nodevals.py) on a grid containing this one
        from nodevals import NodeVals
        stp = int(sys.argv[15])
        Xs = NodeVals(sys.argv[13], 0, stp).get(ks, list(range(PX.nser)), 0)
        if which == 'G':
            Zs = NodeVals(sys.argv[14], 0, stp).get(ks, list(range(PX.nser)), 0)
    else:
        Wre, Wim = node_weights(ks, Nz, PX.Kz)
        Xs = eval_at_nodes(PX, Wre, Wim, list(range(PX.nser)))
        if which == 'G':
            PZ = Pred(spc)
            if PZ.Kz != PX.Kz:
                Wre, Wim = node_weights(ks, Nz, PZ.Kz)
            Zs = eval_at_nodes(PZ, Wre, Wim, list(range(PZ.nser)))
    f.write(f'# predictor evaluated {time.time() - t0:.1f}s\n')
    ok = True
    worst = arb(0)
    for r, k in enumerate(ks):
        nd = mp.Node(zs[r], n, Nx)
        X = Xs[r]
        P = nd.pieces(X)
        if which == 'F':
            rows, sc = nd.F(X, P)
        else:
            rows, sc = nd.G(X, Zs[r], P)
            rho = X[5 * n + 2]
            rows = [rho * v for v in rows]
            sc = [rho * s for s in sc]
        bounds = []
        for v in rows:
            m = arb(0)
            for t in v.x:
                m = m.max(ub(t))
            bounds.append(m)
        bounds += [ub(s) for s in sc]
        nodemax = arb(0)
        for b in bounds:
            nodemax = nodemax.max(b)
        worst = worst.max(nodemax)
        good = nodemax < thr
        ok = ok and good
        f.write(f'{k} ' + ' '.join(fup(b) for b in bounds) + f' {"ok" if good else "FAIL"}\n')
        f.flush()
    f.write(f'# worst {worst.str(5)} thr {thr.str(5)} all_ok={ok} time {time.time() - t0:.1f}s\n')
    f.close()
    print('worst', worst.str(5), 'ok', ok)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
