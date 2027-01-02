"""usage: dsolve.py <dspec[,dspec,...]> <N:bits,N:bits,...> [N0:bits0]
dspec: a rational like 4, 3/2, 1.5, or e:K meaning d = 1 + 2^-K, or E:x meaning d = 1 + x (x decimal string).
The stage bits may be an expression in K (K = the e:K exponent), e.g. 16:K+800.
First spec: path from d=2 (N0:bits0, default 24 : 300, or K+400 for e:K); later specs: path from the previous solution.
Path in u = log(d-1) with adaptive steps and a log-linear extrapolation predictor, then warm-started stages
(ONE solver feig.py, d a parameter).  For N <= 80 delta = the real eigenvalue > 1.3 with the smoothest eigenvector (the truncated
Taylor-basis matrix also has huge spurious eigenvalues for d > 2); for N > 80, inverse iteration from the previous stage's delta/eigenvector.
Output out/d_<dspec>_N<N>_b<bits>.txt : d, alpha, delta, next eigenvalues, tail, last coefficient."""
import sys, time, os
import os as _os
if _os.environ.get('FEIG_PYLIBS'): sys.path.insert(0, _os.environ['FEIG_PYLIBS'])
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from feig import *
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
specs = sys.argv[1].split(',')
stage_exprs = [tuple(s.split(':')) for s in sys.argv[2].split(',')]
def kof(spec): return int(spec[2:]) if spec.startswith('e:') else 0
N0, b0 = (int(x) for x in sys.argv[3].split(':')) if len(sys.argv) > 3 else (24, max(300, max(kof(s) for s in specs) + 400))
def dval(spec):
    if spec.startswith('e:'): return arb(1) + arb(2) ** (-int(spec[2:]))
    if spec.startswith('E:'): return arb(1) + arb(spec[2:])
    f = Fraction(spec)
    return arb(f.numerator) / arb(f.denominator)
def log(s): print(s, flush=True)

def pick_delta(M, N):
    """delta = the real eigenvalue > 1.3 whose eigenvector is smoothest (smallest tail |h_{N-1}|/max|h_k|); returns (tail, lam, vec, eigenvalue list)."""
    E, R = acb_mat(M).eig(right=True, algorithm='approx')
    best = None
    for i, e in enumerate(E):
        x = float(e.real.mid())
        if x > 1.3 and abs(float(e.imag.mid())) < 1e-8 * x:
            mx = max(abs(R[k, i]).mid() for k in range(N))
            tail = float((abs(R[N - 1, i]).mid() / mx))
            if best is None or tail < best[0]:
                best = (tail, e.real.mid(), arb_mat(N, 1, [R[k, i].real.mid() for k in range(N)]))
    return best + (sorted(E, key=lambda z: -abs(z.mid())),)


def inv_iter(M, lam, v, N, bits, iters, dg):
    """Inverse iteration with shift update; the normalisation index is FIXED (largest component of the seed, which is zero-padded
    from the previous N), unlike eig_refine whose argmax|y| index can land on a padded zero component and stall."""
    ctx.prec = bits
    i0 = max(range(N), key=lambda i: abs(v[i, 0].mid()))
    I = arb_mat(N, N)
    for k in range(N): I[k, k] = 1
    lam = arb(lam).mid(); v = v * (arb(1) / v[i0, 0])
    for it in range(iters):
        y = (M - lam * I).solve(v, algorithm='approx')
        new = lam + v[i0, 0] / y[i0, 0]
        v = arb_mat(N, 1, [(x / y[i0, 0]).mid() for x in y.entries()])
        d = abs(new - lam).mid(); lam = new.mid()
        if d == 0 or d < arb(10) ** (-dg): break
    return lam, v

def vtail(v, N):
    mx = max(abs(v[k, 0]).mid() for k in range(N))
    return float(abs(v[N - 1, 0]).mid() / mx)

a = al = None
u = 0.0; prev = None   # prev = (u, a, ln|alpha|) of the last accepted path point
delta = None; dv = None
for spec in specs:
    k = kof(spec)
    ctx.prec = b0
    dt = dval(spec)
    ut = float((dt - 1).log())
    if a is None:
        a = [arb(1), arb('-1.5276330'), arb('0.1048152'), arb('0.0267057'), arb('-0.0035274')]
        al = arb('-2.5029')
        a, al = solve_fixed(a, al, N0, b0, 40, log=lambda s: None, d=2)
        u = 0.0; prev = None
    else:
        a = [arb(x).mid() for x in a[:N0]]; a += [arb(0)] * (N0 - len(a)); al = arb(al).mid(); prev = None
    h = 0.1
    sgn = -1 if ut < u else 1
    T0 = time.time()
    while abs(ut - u) > 1e-9:
        un = u + sgn * min(h, abs(ut - u))
        dn = dt if abs(ut - un) < 1e-9 else arb(un).exp() + 1
        try:
            if prev is None:
                ag, alg = a, al
            else:   # log-linear extrapolation of alpha, linear of a, from the last two accepted points
                du = max(-3.0, min(3.0, (un - u) / (u - prev[0])))
                ag = [(a[j] + (a[j] - prev[1][j]) * du).mid() for j in range(N0)]
                alg = -((-al).log() + ((-al).log() - prev[2]) * du).exp()
            a2, al2 = solve_fixed(ag, alg, N0, b0, 40, maxit=8, log=(log if h < 1e-4 else (lambda s: None)), d=dn)
            res = max(abs(f).mid() for f in residual(a2, al2, N0, dn))
            ok = res < arb(10) ** (-8)   # path points only need to be good Newton starts for the stage solves
            if not ok: log(f"  step rejected u={u:.3f}->{un:.3f} h={h:.3g} res={res.str(3)}")
        except Exception as e:
            log(f"  step failed u={u:.3f}->{un:.3f}: {type(e).__name__} {str(e)[:80]}")
            ok = False
        if ok:
            prev = (u, a, (-al).log()); a, al, u = a2, al2, un
            h = min(h * 1.5, 8.0)
        else:
            h /= 2; prev = None
            if h < 1e-6:
                if abs(ut - u) < 1e-2: break   # close enough: the stage Newton below converges from here
                raise SystemExit(f'path failed at u={u}')
    log(f'path to d={dt.str(20)} done in {time.time()-T0:.1f}s alpha={al.str(15)}')
    delta = None
    for Nexpr, bexpr in stage_exprs:
        N = int(Nexpr); bits = int(eval(bexpr, {'K': k}))
        ctx.prec = bits
        dg = int(bits * 0.30103) - 12
        d = dval(spec)
        t = time.time()
        a, al = solve_fixed(a, al, N, bits, dg, log=log, d=d)
        ctx.prec = bits
        res = max(abs(f).mid() for f in residual(a, al, N, d))
        M = Lmatrix(a, al, N, d=d)
        if N <= 80 or delta is None:
            tail, lam0, vec, ev = pick_delta(M, N)
            lam, v = eig_refine(M, lam0, N, bits, iters=4, seed=vec, log=lambda s: None)
        else:
            seed = arb_mat(N, 1, [dv[k2, 0] if k2 < dv.nrows() else arb(0) for k2 in range(N)])
            lam, v = inv_iter(M, delta, seed, N, bits, 60, dg)
            tail = vtail(v, N); lam0 = lam; ev = []
        delta, dv = lam.mid(), v
        log(f'  delta {lam.str(15)} tail {tail:.2e}; refine moved {abs(lam-lam0).mid().str(3)}')
        log(f'd={spec} N={N} bits={bits} time {time.time()-t:.1f}s residual 1e{float(res.log()/arb(10).log()):.1f}')
        with open(os.path.join(HERE, 'out', f'd_{spec.replace("/", "_").replace(":", "_")}_N{N}_b{bits}.txt'), 'w') as f:
            f.write('d %s\n' % d.str(dg, radius=False))
            f.write('alpha %s\n' % al.str(dg, radius=False))
            f.write('delta %s\n' % lam.str(dg, radius=False))
            for j, e in enumerate(ev[:8]):
                f.write('ev%d %s %s\n' % (j, e.real.str(30, radius=False), e.imag.str(5, radius=False)))
            f.write('tail %.3e\n' % tail)
            f.write('alast %s\n' % abs(a[-1]).str(5, radius=False))
            f.write('a1 %s\n' % a[1].str(dg, radius=False))
