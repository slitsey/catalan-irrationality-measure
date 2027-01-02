"""Predictor values (and z d/dz values) at every node of a parameter grid, computed once per grid.

z_k = r exp(2 pi i k/N), k = 0..N/2 (the other half by conjugation: real coefficients).  For each series with
coefficients c_a (a < Kz) the folded coefficients c'_t = sum_{a = t mod N} c_a r^a (exact, arb) give
p(z_k) = sum_t c'_t w^(t k) = N * IDFT(c')_k (acb.dft inverse, ball arithmetic: rigorous radii), and z p'(z) from
a c_a likewise.  Stored per node and series as a 256-bit two's complement fixed point midpoint (x 2^-248) for the real
and imaginary parts plus an outward radius (float64) covering the ball radius and the fixed-point rounding.

usage: nodevals.py part pred.npy N r_num/r_den i0 i1 out_prefix [prec=320] [deriv=1] [k0 k1]
       nodevals.py merge out.npy N nser part files...       -> memmap (K, nser, 2 [val, deriv], 9) float64 view:
           per (k, series, kind): 4 uint64 limbs of Re, 4 of Im (as float64 bit patterns), radius
Loader: NodeVals(path).get(ks, series, kind) -> list per node of acb lists (kind 0 values, 1 z d/dz values).
"""
import sys, math, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import numpy as np
from flint import acb, arb, fmpq, fmpz, ctx
from pred import Pred, SHIFT

TWO = 2 ** 256


def enc(x):
    """arb -> (int midpoint m with |x - m 2^-248| <= err, err) ; err covers the ball radius and rounding."""
    m = int((x.mid() * arb(2) ** SHIFT).floor().unique_fmpz())
    assert abs(m) < 2 ** 255, ('256-bit fixed-point overflow: |value| >= 128', float(x.mid()))   # audit F3
    err = (x - arb(m) * arb(2) ** (-SHIFT)).abs_upper()
    return m, err


def part():
    path, N, rq, i0, i1, outp = sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
    ctx.prec = int(sys.argv[8]) if len(sys.argv) > 8 else 320
    deriv = (int(sys.argv[9]) if len(sys.argv) > 9 else 1) == 1
    k0 = int(sys.argv[10]) if len(sys.argv) > 10 else 0
    k1 = int(sys.argv[11]) if len(sys.argv) > 11 else N // 2 + 1
    num, den = map(int, rq.split('/'))
    r = arb(fmpq(num, den))
    P = Pred(path)
    t0 = time.time()
    rp = [arb(1)]
    for a in range(1, P.Kz):
        rp.append(rp[-1] * r)
    K = k1 - k0
    nk = 2 if deriv else 1
    limbs = np.zeros((K, i1 - i0, nk, 2, 4), dtype=np.uint64)
    rad = np.zeros((K, i1 - i0, nk), dtype=np.float64)
    sc = arb(2) ** (-SHIFT)
    for ii, i in enumerate(range(i0, i1)):
        ints = P.ints(i)
        for kind in range(nk):
            fold = [arb(0)] * N
            for a, m in enumerate(ints):
                if m:
                    c = arb(fmpz(m)) * sc * rp[a]
                    if kind:
                        c = c * a
                    fold[a % N] += c
            vals = acb.dft([acb(f) for f in fold], True)
            for kk in range(K):
                v = vals[k0 + kk] * N
                for part_, x in enumerate((v.real, v.imag)):
                    m, err = enc(x)
                    u = m % TWO
                    limbs[kk, ii, kind, part_] = [(u >> (64 * t)) & 0xFFFFFFFFFFFFFFFF for t in range(4)]
                    e = float(err.upper().mid())
                    rad[kk, ii, kind] = max(rad[kk, ii, kind], math.nextafter(math.nextafter(e, math.inf), math.inf))
    np.save(f'{outp}_{i0}_{i1}_limbs.npy', limbs)
    np.save(f'{outp}_{i0}_{i1}_rad.npy', rad)
    with open(f'{outp}_{i0}_{i1}.log', 'w') as f:
        f.write(f'nodevals part N={N} r={rq} series {i0}..{i1} k {k0}..{k1} prec={ctx.prec} deriv={deriv} '
                f'time {time.time() - t0:.1f}s max rad {rad.max():.3e}\n')
    print('done', time.time() - t0)


def merge():
    outp, N, nser = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    parts = sorted(sys.argv[5:], key=lambda f: int(Path(f).name.split('_')[-3]))
    first = np.load(parts[0], mmap_mode='r')
    K, _, nk = first.shape[:3]
    L = np.lib.format.open_memmap(outp + '_limbs.npy', mode='w+', dtype=np.uint64, shape=(K, nser, nk, 2, 4))
    R = np.lib.format.open_memmap(outp + '_rad.npy', mode='w+', dtype=np.float64, shape=(K, nser, nk))
    pos = 0
    for f in parts:
        i0, i1 = int(Path(f).name.split('_')[-3]), int(Path(f).name.split('_')[-2])
        assert i0 == pos, ('gap', f)
        L[:, i0:i1] = np.load(f)
        R[:, i0:i1] = np.load(f.replace('_limbs.npy', '_rad.npy'))
        pos = i1
    assert pos == nser, pos
    L.flush(); R.flush()
    print('merged', K, nser, nk)


class NodeVals:
    """node values of one grid: get(ks, series, kind) -> [[acb]] (balls containing the exact values)."""

    def __init__(self, prefix, k_offset=0, step=1):
        self.L = np.load(prefix + '_limbs.npy', mmap_mode='r')
        self.R = np.load(prefix + '_rad.npy', mmap_mode='r')
        self.k_offset, self.step = k_offset, step          # grid index of stored row 0, subgrid step

    def get(self, ks, series, kind=0):
        sc = arb(2) ** (-SHIFT)
        out = []
        for k in ks:
            row = (k * self.step) - self.k_offset
            Lk = np.asarray(self.L[row, series[0]:series[-1] + 1, kind])
            Rk = np.asarray(self.R[row, series[0]:series[-1] + 1, kind])
            vals = []
            for j in range(len(series)):
                parts = []
                for p in (0, 1):
                    u = int(Lk[j, p, 0]) | (int(Lk[j, p, 1]) << 64) | (int(Lk[j, p, 2]) << 128) | (int(Lk[j, p, 3]) << 192)
                    if u >= TWO // 2:
                        u -= TWO
                    parts.append(arb(fmpz(u)) * sc)
                e = arb(Rk[j])
                vals.append(acb(parts[0], parts[1]) + acb(arb(0, e), arb(0, e)))
            out.append(vals)
        return out


if __name__ == '__main__':
    {'part': part, 'merge': merge}[sys.argv[1]]()
