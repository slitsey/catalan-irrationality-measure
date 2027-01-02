"""Proposal step (untrusted): polynomial right-inverse proposals Cprop(z) of degree < Kc in z from the node
values C_k (inv_prop.py), by the analytic part of the 4096-point DFT.  Real coordinates: C(conj z) = conj C(z),
so C_{4096-k} = conj(C_k) and the coefficients are real.  usage: inv_fit.py ip_dir Kc out.npy
Writes float64 array (Kc, 2, 223, 175) of raw coefficients (of z^a, not normalised).  These float64 numbers are
the exact (dyadic) data of the certificate.  Logs the size of the discarded modes."""
import sys
from pathlib import Path
import numpy as np


def main():
    ipd, Kc, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    N = 4096
    half = N // 2
    H = np.zeros((half + 1, 2, 223, 175), complex)
    for k in range(half + 1):
        H[k] = np.load(Path(ipd) / f'C_{k}.npy')
    raw = np.lib.format.open_memmap(outp, mode='w+', dtype=np.float64, shape=(Kc, 2, 223, 175))
    mags2 = np.zeros((N, 2))
    maximag = 0.0
    scale = (1.001 ** np.arange(Kc))[:, None]
    for sp in range(2):
        for row in range(223):
            v = np.zeros((N, 175), complex)
            v[:half + 1] = H[:, sp, row, :]
            v[half + 1:] = np.conj(H[1:half][::-1, sp, row, :])     # C_{N-k} = conj(C_k)
            co = np.fft.fft(v, axis=0) / N                          # c'_a = (1/N) sum_k C(z_k) w^{-ka}
            mags2[:, sp] += np.sum(abs(co) ** 2, axis=1)
            maximag = max(maximag, abs(co.imag).max())
            raw[:, sp, row, :] = co[:Kc].real / scale
    raw.flush()
    mags = np.sqrt(mags2)
    with open(outp + '.log', 'w') as f:
        f.write(f'# inv_fit params ip={ipd} Kc={Kc}; HS norm of mode a (normalised variable), max per 128 modes, per derivative\n')
        for a0 in range(0, N, 128):
            f.write(f'{a0} ' + ' '.join(f'{mags[a0:a0 + 128, s].max():.2e}' for s in (0, 1)) + '\n')
        f.write(f'max imag part {maximag:.2e}\n')
        f.write(f'discarded modes (a >= Kc) HS max {mags[Kc:].max():.3e}\n')
    print('done')


if __name__ == '__main__':
    main()
