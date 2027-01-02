"""Ball values of the polynomial proposals Cprop(z) (exact float64 coefficients) at the nodes
z_k = 1.001 exp(2 pi i k/4096), k = 0..2048, by exact-input acb.dft (no Horner).  Also the global coefficient
sums needed by the parameter majorants.  usage: inv_cval.py coef.npy e0 e1 out_prefix
Entries are indexed e = (sp*223 + row)*175 + col.  Writes out_prefix_<e0>_<e1>.npy (2049, e1-e0, 3) float64
[re_mid, im_mid, rad] with |value - (re_mid + i im_mid)| <= rad (rad rounded up).
usage (merge): inv_cval.py merge out_dir part files...   -> out_dir/cvals_all.npy (2049, 2*223*175, 3)"""
import sys, math, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import numpy as np
from flint import acb, arb, fmpq, ctx


def fup(x):
    v = float(x.upper().mid())
    return math.nextafter(math.nextafter(v, math.inf), math.inf)


def merge():
    outd, parts = sys.argv[2], sys.argv[3:]
    rng = sorted((int(Path(f).stem.split('_')[-2]), int(Path(f).stem.split('_')[-1]), f) for f in parts)
    E = 2 * 223 * 175
    assert rng[0][0] == 0 and rng[-1][1] == E and all(rng[i][1] == rng[i + 1][0] for i in range(len(rng) - 1)), 'gaps'
    out = np.lib.format.open_memmap(str(Path(outd) / 'cvals_all.npy'), mode='w+', dtype=np.float64, shape=(2049, E, 3))
    for e0, e1, f in rng:
        out[:, e0:e1] = np.load(f)
    out.flush()
    print('merged', len(rng), 'parts')


def main():
    if sys.argv[1] == 'merge':
        return merge()
    path, e0, e1, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    ctx.prec = 80
    t0 = time.time()
    co = np.load(path, mmap_mode='r')
    Kc = co.shape[0]
    N, half = 4096, 2048
    r = arb(fmpq(1001, 1000))
    rp = [arb(1)]
    for a in range(1, Kc):
        rp.append(rp[-1] * r)
    out = np.zeros((half + 1, e1 - e0, 3))
    flat = co.reshape(Kc, -1)
    for e in range(e0, e1):
        col = np.ascontiguousarray(flat[:, e])
        seq = [acb(arb(float(col[a])) * rp[a]) for a in range(Kc)] + [acb(0)] * (N - Kc)
        vals = acb.dft(seq, True)
        for k in range(half + 1):
            v = vals[k] * N
            rm, im = float(v.real.mid()), float(v.imag.mid())
            err = (v.real - rm).abs_upper() + (v.imag - im).abs_upper()
            out[k, e - e0] = (rm, im, fup(err))
    np.save(f'{outp}_{e0}_{e1}.npy', out)
    print('done', time.time() - t0)


if __name__ == '__main__':
    main()
