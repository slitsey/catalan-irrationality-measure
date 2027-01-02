"""Exact predictor data: coefficient of z^a xi^j is m * 2^-SHIFT with m a signed 256-bit integer
(stored little-endian in uint8 arrays of shape (n_series, Kz, 32)).

Evaluation at parameter nodes z_k = 1.001 exp(2 pi i k/Nz) avoids Horner (rectangular acb
multiplication by a rotated argument loses up to sqrt2 per step): the powers are formed directly,
z_k^a = 1.001^a (cos + i sin)(2 pi k a/Nz), each with a tiny radius, and the sums are real arb_mat
products (real coefficients)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
import numpy as np
from flint import acb, arb, acb_poly, arb_mat, fmpq, fmpz, ctx

SHIFT = 248


class Pred:
    def __init__(self, path):
        self.path = path
        self.raw = np.load(path, mmap_mode='r')
        self.nser, self.Kz, _ = self.raw.shape

    def ints(self, i):
        b = np.ascontiguousarray(self.raw[i]).tobytes()
        return [int.from_bytes(b[32 * a:32 * a + 32], 'little', signed=True) for a in range(self.Kz)]

    def coefs(self, i):
        s = arb(2) ** (-SHIFT)
        return [arb(fmpz(m)) * s for m in self.ints(i)]

    def abs_sums(self, i, weights):
        """sum_a |c_a| * weights[a], float, rounded up by a safe relative margin."""
        m = np.array([abs(x) for x in self.ints(i)], dtype=float)
        return float(np.dot(m, weights)) * 2.0 ** (-SHIFT) * (1 + 1e-9)

    def _abs_block(self, i0, i1):
        """float |m| for series i0..i1-1 (two's complement negated on the 64-bit limbs before conversion)."""
        L = np.ascontiguousarray(self.raw[i0:i1]).view('<u8').reshape(i1 - i0, self.Kz, 4).copy()
        neg = (L[:, :, 3] >> np.uint64(63)) == 1
        Ln = ~L[neg]
        carry = np.ones(Ln.shape[0], dtype=bool)
        for t in range(4):
            old = Ln[:, t]
            new = old + carry.astype(np.uint64)
            carry = carry & (old == np.uint64(0xFFFFFFFFFFFFFFFF))
            Ln[:, t] = new
        L[neg] = Ln
        f = np.zeros((i1 - i0, self.Kz))
        for t in (3, 2, 1, 0):
            f = f * 2.0 ** 64 + L[:, :, t].astype(np.float64)
        return f

    def abs_sums_all(self, weights):
        """sum_a |c_a| * weights[a] per series, float, rounded up by the relative margin 1e-9 (the float error of
        |m| is below 1e-15 relative and of the nonnegative dot product below 1e-12).  Computed in blocks of 128 series
        (no full copy of the coefficient array) and cached on disk per (file, weights) next to the predictor."""
        import hashlib
        w = np.asarray(weights, dtype=np.float64)
        key = hashlib.sha1(w.tobytes()).hexdigest()[:16]
        cache = Path(str(self.path) + f'.abssum_{key}.npy')
        if cache.exists():
            return list(np.load(cache))
        out = np.zeros(self.nser)
        for i0 in range(0, self.nser, 128):
            i1 = min(i0 + 128, self.nser)
            out[i0:i1] = self._abs_block(i0, i1) @ w
        out = out * 2.0 ** (-SHIFT) * (1 + 1e-9)
        tmp = Path(str(cache) + f'.{np.random.randint(1 << 30)}.tmp.npy')
        np.save(tmp, out)
        try:
            tmp.replace(cache)
        except OSError:
            pass
        return list(out)


def root_table(Nz):
    """cos and sin of 2 pi m/Nz, m < Nz, each computed directly from the exact rational angle."""
    cs, sn = [], []
    for m in range(Nz):
        t = arb(fmpq(2 * m, Nz))
        cs.append(t.cos_pi())
        sn.append(t.sin_pi())
    return cs, sn


_RT = {}


def node_weights(ks, Nz, Kz, deriv=False, radius=None):
    """real arb_mat pair (Wre, Wim), rows = nodes, cols = a: 1.001^a cos/sin(2 pi k a/Nz) (times a if deriv)."""
    if Nz not in _RT:
        _RT[Nz] = root_table(Nz)
    cs, sn = _RT[Nz]
    r = arb(radius if radius is not None else fmpq(1001, 1000))
    rp = [arb(1)]
    for a in range(1, Kz):
        rp.append(rp[-1] * r)
    if deriv:
        rp = [rp[a] * a for a in range(Kz)]
    Wre = arb_mat(len(ks), Kz)
    Wim = arb_mat(len(ks), Kz)
    for row, k in enumerate(ks):
        for a in range(Kz):
            m = (k * a) % Nz
            Wre[row, a] = rp[a] * cs[m]
            Wim[row, a] = rp[a] * sn[m]
    return Wre, Wim


def vstack(A, B):
    M = arb_mat(A.nrows() + B.nrows(), A.ncols())
    for i in range(A.nrows()):
        for j in range(A.ncols()):
            M[i, j] = A[i, j]
    for i in range(B.nrows()):
        for j in range(B.ncols()):
            M[A.nrows() + i, j] = B[i, j]
    return M


def eval_values_and_derivs(P, ks, Nz, series, radius=None):
    """values and z-derivative sums (a c_a z^a) at the nodes, one pass over the coefficient matrix."""
    W = node_weights(ks, Nz, P.Kz, radius=radius)
    Wd = node_weights(ks, Nz, P.Kz, deriv=True, radius=radius)
    out = eval_at_nodes(P, vstack(W[0], Wd[0]), vstack(W[1], Wd[1]), series)
    return out[:len(ks)], out[len(ks):]


def eval_at_nodes(P, Wre, Wim, series, block=256):
    """values (list per node of acb list over `series`) of the real polynomials at the nodes."""
    nn = Wre.nrows()
    out = [[None] * len(series) for _ in range(nn)]
    sc = arb(2) ** (-SHIFT)
    for b0 in range(0, len(series), block):
        sl = series[b0:b0 + block]
        I = [P.ints(i) for i in sl]
        Cm = arb_mat([[I[c][a] for c in range(len(sl))] for a in range(P.Kz)])     # exact integers
        Re = (Wre * Cm) * sc
        Im = (Wim * Cm) * sc
        for row in range(nn):
            for col in range(len(sl)):
                out[row][b0 + col] = acb(Re[row, col], Im[row, col])
    return out
