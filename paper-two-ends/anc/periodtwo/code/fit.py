"""Assemble the real polynomial predictors from node solutions (proposal step; untrusted).
usage: fit.py nodes_dir N rad n out_prefix i0 i1 [Kout]   (keep z-degrees < Kout <= N; series i0 <= i < i1 of the 2(5n+3) shape+spec series;
       writes out_prefix_part_i0_i1.npy and _decay_i0_i1.txt)
       fit.py merge out_prefix n part files...  (writes out_prefix_shape.npy, out_prefix_spec.npy, out_prefix_decay.txt)
Final files out_prefix_shape.npy and out_prefix_spec.npy: int8 byte arrays (n_series, Kz, 32) holding
signed 256-bit little-endian integers m; the coefficient is m * 2^-248, the coefficient of
z^a xi^j (raw z, not normalized).  Series order: V,E,h,B,K blocks of n spatial coefficients, then
beta,d,rho  (spec: v,e,H,b,j, bdot, rdot, ell).  Also writes a decay report.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from mp import dec
from flint import acb, arb, ctx, fmpq, fmpz

SHIFT = 248


def merge():
    outp, n = sys.argv[2], int(sys.argv[3])
    nser = 5 * n + 3
    parts = sorted(sys.argv[4:], key=lambda f: int(Path(f).stem.split('_')[-2]))
    arrs = [np.load(f) for f in parts]
    out = np.concatenate(arrs, axis=0)
    assert out.shape[0] == 2 * nser, out.shape
    np.save(outp + '_shape.npy', out[:nser])
    np.save(outp + '_spec.npy', out[nser:])
    with open(outp + '_decay.txt', 'w') as f:
        for pth in parts:
            f.write(Path(pth.replace('_part_', '_decay_').replace('.npy', '.txt')).read_text())
    print('merged', out.shape)


def main():
    if sys.argv[1] == 'merge':
        return merge()
    nodes, N, rad, n, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5]
    i0, i1 = int(sys.argv[6]), int(sys.argv[7])
    Kout = int(sys.argv[8]) if len(sys.argv) > 8 else N
    ctx.prec = 320
    nser = 5 * n + 3
    half = N // 2
    vals = [[None] * (half + 1) for _ in range(i1 - i0)]
    for k in range(half + 1):
        L = [l for l in (Path(nodes) / f'node_{k}.txt').read_text().split('\n')[1:] if l.strip()]
        assert len(L) == 2 * nser, (k, len(L))
        for i in range(i0, i1):
            re_, im_ = L[i].split()
            vals[i - i0][k] = acb(arb(dec(re_)), arb(dec(im_)))
    # The node solutions are exact solutions at the double-precision points zt_k = complex(1.001*exp(2 pi i k/N))
    # used by solve.py, not at z_k.  Interpolate through the actual points: with t_k = (zt_k - z_k)/z_k and the
    # normalised coefficients g_a of p, p(zt_k) = sum_m t_k^m/m! * N*IDFT(falling(a,m) g_a)_k; iterate
    # v <- X - sum_{m>=1} (...) starting from v = X (each sweep gains a factor about |t| * degree ~ 1e-14).
    import math as _m
    zt = [complex(float(rad) * np.exp(2j * np.pi * k / N)) for k in range(half + 1)]
    tk = []
    for k in range(N):
        kk = k if k <= half else N - k
        zx = acb(arb(dec(rad))) * acb(arb(fmpq(2 * kk, N))).exp_pi_i()
        zf = acb(arb(zt[kk].real), arb(zt[kk].imag))
        t = (zf - zx) / zx
        tk.append(t if k <= half else t.conjugate())
    MS = [1, 2, 4, 5]                          # Taylor orders used in the successive sweeps
    tpow = {m: [t ** m / _m.factorial(m) for t in tk] for m in range(1, max(MS) + 1)}
    fall = {m: [arb(_m.perm(a, m)) for a in range(N)] for m in range(1, max(MS) + 1)}
    sweep_log = []
    radq = dec(rad)
    rpow = [arb(1)]
    rinv = 1 / arb(radq)
    report = []
    out = np.zeros((i1 - i0, Kout, 32), dtype=np.uint8)
    for i in range(i1 - i0):
        v = vals[i]
        Xf = v + [v[N - k].conjugate() for k in range(half + 1, N)]
        cur = Xf
        chg = []
        for mmax in MS:
            g = acb.dft(cur)                     # = N * g_a
            corr = [acb(0)] * N
            for m in range(1, mmax + 1):
                dm = acb.dft([g[a] * fall[m][a] for a in range(N)], True)     # = IDFT(falling * N g) = N*IDFT(falling g)/N*N
                corr = [cc + dd * tp for cc, dd, tp in zip(corr, dm, tpow[m])]
            new = [x - cc for x, cc in zip(Xf, corr)]
            dmax = 0.0
            for a_, b_ in zip(new, cur):
                dmax = max(dmax, float((a_ - b_).mid().abs_upper()))
            chg.append(dmax)
            cur = new
        sweep_log.append(chg)
        co = acb.dft(cur)
        sc = arb(1)
        mags = []
        for a in range(N):
            c = (co[a] / N) * sc
            sc = sc * rinv
            x = c.real.mid()
            m = int((x * arb(2) ** SHIFT).floor().unique_fmpz())
            if a < Kout:
                out[i, a] = np.frombuffer(m.to_bytes(32, 'little', signed=True), dtype=np.uint8)
            mags.append(abs(float(c.real.mid())) + abs(float(c.imag.mid())))
        report.append([max(mags[j:j + 256]) for j in range(0, N, 256)])
        vals[i] = None
    np.save(f'{outp}_part_{i0}_{i1}.npy', out)
    with open(f'{outp}_decay_{i0}_{i1}.txt', 'w') as f:
        f.write(f'# params nodes={nodes} N={N} rad={rad} n={n} SHIFT={SHIFT} series {i0}..{i1}; max |coef| (raw) per block of 256 z-degrees\n')
        f.write('# node-shift sweeps (max change per sweep, over these series): ' + ' '.join(f'{max(c[j] for c in sweep_log):.1e}' for j in range(len(MS))) + '\n')
        for i, r in enumerate(report):
            f.write(f'{i0 + i} ' + ' '.join(f'{x:.1e}' for x in r) + '\n')
    print('done')


if __name__ == '__main__':
    main()
