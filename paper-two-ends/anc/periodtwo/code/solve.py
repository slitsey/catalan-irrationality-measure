"""Proposal generation: solve F=0 and G=0 at parameter nodes z_k = rad*exp(2 pi i k/N),
float Newton then multiprecision defect correction (float LU, Arb residuals, midpoints).
Untrusted; its output is only data for the certificate.

usage: solve.py N rad n M k0 k1 outdir [prec [seed_shape.npy seed_spec.npy]]
With seed files (Pred format), the seed at each node is the multiprecision value of those polynomials there
(no float stage; only the float Jacobian inverse is formed for the defect correction).
writes outdir/node_<k>.txt with X and Z midpoints (decimal, 85 digits) for k0<=k<k1.
"""
import sys, time, os
os.environ['OPENBLAS_NUM_THREADS'] = '2'
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import fl
import mp
from flint import acb, arb, ctx, fmpq

TOL_F, TOL_G = 1e-66, 1e-66


def tofloat(lst):
    return np.array([complex(float(t.real.mid()), float(t.imag.mid())) for t in lst])


def toacb(vec):
    return [acb(complex(t)) for t in vec]


def refine(res_fun, Xmp, J, tol, log, tag):
    Jinv = np.linalg.inv(J)
    for it in range(12):
        r = res_fun(Xmp)
        rf = tofloat(r)
        err = np.abs(rf).max()
        log(f'  {tag} it {it} max|res| {err:.3e}')
        if err < tol:
            return Xmp, err
        dx = Jinv @ rf
        Xmp = [x - acb(complex(d)) for x, d in zip(Xmp, dx)]
    return Xmp, err


def chord(fun, jac, X, log, tag):
    J = jac(X)
    Ji = np.linalg.inv(J)
    for it in range(30):
        f = fun(X)
        e = np.abs(f).max()
        if e < 1e-15:
            break
        if it in (6, 14):
            J = jac(X); Ji = np.linalg.inv(J)
        X = X - Ji @ f
    log(f'  float {tag} chord its {it} |res| {e:.2e}')
    return X, J, Ji


def refine_inv(res_fun, Xmp, Ji, tol, log, tag):
    for it in range(40):
        rf = tofloat(res_fun(Xmp))
        err = np.abs(rf).max()
        if it < 3:
            log(f'  {tag} mp it {it} max|res| {err:.3e}')
        if err < tol or not np.isfinite(err):
            break
        dx = Ji @ rf
        Xmp = [x - acb(complex(d)) for x, d in zip(Xmp, dx)]
    log(f'  {tag} mp its {it} max|res| {err:.3e}')
    return Xmp, err


def solve_node(z, n, M, prec, log, seed=None):
    ctx.prec = prec
    nd = fl.Node(z, n, 2 * M)
    if seed is None:
        X, Z, s, xr = fl.old_predictor(z, n)
        X, JF, JFi = chord(nd.F, nd.DF, X, log, 'F')
        Z, JG, JGi = chord(lambda Z_: nd.G(X, Z_), lambda Z_: nd.DZG(X, Z_), Z, log, 'G')
        X0, Z0 = toacb(X), toacb(Z)
    else:
        X0, Z0 = seed
        X, Z = tofloat(X0), tofloat(Z0)
        JFi = np.linalg.inv(nd.DF(X))
        JGi = np.linalg.inv(nd.DZG(X, Z))
    zz = acb(complex(z))
    mnd = mp.Node(zz, n, M)

    def resF(Xm):
        return mnd.coef_residual(*mnd.F(Xm))
    Xm, eF = refine_inv(resF, X0, JFi, TOL_F, log, 'F')
    P = mnd.pieces(Xm)

    def resG(Zm):
        return mnd.coef_residual(*mnd.G(Xm, Zm, P))
    Zm, eG = refine_inv(resG, Z0, JGi, TOL_G, log, 'G')
    return Xm, Zm, eF, eG


def main():
    N, rad, n, M, k0, k1, outdir = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
    prec = int(sys.argv[8]) if len(sys.argv) > 8 else 288
    seeds = None
    if len(sys.argv) > 10:
        from pred import Pred, node_weights, eval_at_nodes
        todo = [k for k in range(k0, k1) if not (Path(outdir) / f'node_{k}.txt').exists()]
        ctx.prec = prec
        seeds = {}
        if todo:
            PX, PZ = Pred(sys.argv[9]), Pred(sys.argv[10])
            # seed polynomials evaluated at the double points actually used below (complex(z) of the float node)
            from flint import arb_mat
            zs = [complex(rad * np.exp(2j * np.pi * k / N)) for k in todo]
            def wts(P):
                Wre, Wim = arb_mat(len(todo), P.Kz), arb_mat(len(todo), P.Kz)
                for r, zf in enumerate(zs):
                    zp = acb(1); za = acb(zf)
                    for a in range(P.Kz):
                        Wre[r, a] = zp.real; Wim[r, a] = zp.imag
                        zp = (zp * za).mid()      # seeds are proposals: drop radii (repeated rotation wraps them)
                return Wre, Wim
            WX = wts(PX)
            SX = eval_at_nodes(PX, *WX, list(range(PX.nser)))
            SZ = eval_at_nodes(PZ, *(WX if PZ.Kz == PX.Kz else wts(PZ)), list(range(PZ.nser)))
            seeds = {k: (SX[r], SZ[r]) for r, k in enumerate(todo)}
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    logf = open(out / f'log_{k0}_{k1}.txt', 'a')

    def log(s):
        print(s, flush=True)
        logf.write(s + '\n')
        logf.flush()
    log(f'params N={N} rad={rad} n={n} M={M} k0={k0} k1={k1} prec={prec}')
    seed = None
    for k in range(k0, k1):
        fn = out / f'node_{k}.txt'
        if fn.exists():
            continue
        t = time.time()
        z = rad * np.exp(2j * np.pi * k / N)
        log(f'node {k} z={z}')
        Xm, Zm, eF, eG = solve_node(z, n, M, prec, log, seeds[k] if seeds else None)
        with open(fn, 'w') as f:
            f.write(f'# node {k} N={N} rad={rad} n={n} M={M} prec={prec} resF={eF:.3e} resG={eG:.3e}\n')
            for t_ in Xm + Zm:
                f.write(t_.real.mid().str(90, radius=False) + ' ' + t_.imag.mid().str(90, radius=False) + '\n')
        log(f'node {k} done {time.time() - t:.1f}s resF {eF:.2e} resG {eG:.2e}')
        seed = None  # the 21 Dec predictor is a better seed (1e-14) than a neighbouring node


if __name__ == '__main__':
    main()
