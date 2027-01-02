"""Proposal step (untrusted): float right-inverse columns at the 4096 parameter nodes, in real Takenaka
coordinates.  usage: inv_prop.py nodes_dir n k0 k1 out_dir [Ms]
For each node z_k = 1.001 exp(2 pi i k/4096) (k0 <= k < k1) and each derivative (shape F, spectral G), the
float operator T on the P-columns is formed (fT.TNode, Ms spatial samples) and
    Cprop_k = (I - P T P)^{-1} restricted to the Jcols (223 x 175)
is saved as complex128 (out_dir/C_<k>.npy, shape (2, 223, 175)).  Also logs cond, ||Cprop||_F, ||Hout|| estimates.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import fT
from basis import BV, BK

JCOLS = list(range(BV.nkept)) + list(range(BV.dim, BV.dim + BK.nkept)) + [220, 221, 222]


def read_node(path, n):
    L = [l for l in Path(path).read_text().split('\n')[1:] if l.strip()]
    v = np.array([complex(float(a), float(b)) for a, b in (l.split() for l in L)])
    N = 5 * n + 3
    return v[:N], v[N:]


def TP_float(z, X, Z, spectral, Ms, n):
    tn = fT.TNode(z, X, Z, spectral, Ms, n)
    Uv, Tsc = tn.build()
    lowV, totV = fT.project(Uv[0], BV)
    lowK, totK = fT.project(Uv[4], BK)
    return np.vstack([lowV, lowK, Tsc]), Uv, (totV, totK, lowV, lowK)


def main():
    nodes, n, k0, k1, outd = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    Ms = int(sys.argv[6]) if len(sys.argv) > 6 else 1024
    out = Path(outd)
    out.mkdir(parents=True, exist_ok=True)
    log = open(out / f'log_{k0}_{k1}.txt', 'a')
    log.write(f'params nodes={nodes} n={n} k0={k0} k1={k1} Ms={Ms}\n')
    for k in range(k0, k1):
        fn = out / f'C_{k}.npy'
        if fn.exists():
            continue
        t = time.time()
        z = 1.001 * np.exp(2j * np.pi * k / 4096)
        X, Z = read_node(Path(nodes) / f'node_{k}.txt', n)
        res = np.zeros((2, 223, 175), complex)
        info = []
        for sp in (0, 1):
            TP, Uv, (tV, tK, lV, lK) = TP_float(z, X, Z, sp, Ms, n)
            A = np.eye(223) - TP
            C = np.linalg.solve(A, np.eye(223)[:, JCOLS])
            res[sp] = C
            vC, jC = Uv[0] @ C, Uv[4] @ C
            lo1, t1 = fT.project(vC, BV); lo2, t2 = fT.project(jC, BK)
            hout = np.sqrt(max(np.sum(t1) - np.sum(abs(lo1) ** 2), 0) + max(np.sum(t2) - np.sum(abs(lo2) ** 2), 0))
            uc = max(np.linalg.norm(u @ C, axis=1).max() for u in Uv)
            info.append(f'sp{sp} cond {np.linalg.cond(A):.3g} |C|F {np.linalg.norm(C):.3g} Hout {hout:.3g} UC {uc:.3g}')
        np.save(fn, res)
        log.write(f'{k} {time.time() - t:.1f}s ' + ' | '.join(info) + '\n')
        log.flush()


if __name__ == '__main__':
    main()
