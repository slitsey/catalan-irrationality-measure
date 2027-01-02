"""Jet majorants (A3 section 3) for the tail transfers (3)-(5): K8 tails of F and rho*G, K7 tails of TC, UC.

A majorant M(s, d) of a function f at the working circle, in one variable (the other held fixed), at the
radius delta > 0 of the jet variable, means: for every point t of the circle (or of the arc the zeroth
orders refer to), f(t + s') = sum_i f_i(t) s'^i with |f_0(t)| <= s and sum_{i>=1} F_i delta^i <= d, where the F_i
are bounds for |f_i(t)| independent of t.  The rules (exact for the nonnegative generating series of A3 section 3):
  sum:        (s1 + s2, d1 + d2)
  product:    (s1 s2, s1 d2 + s2 d1 + d1 d2)
  reciprocal: |f| >= m, d < m:          (1/m, 1/(m - d) - 1/m)
  square root of f, |sqrt f| >= mg, d <= mg^2:  (sqrt s, mg - sqrt(mg^2 - d))
  exponential: (S, S (e^d - 1)), S = sup |e^f|
  composition sum_j c_j u^j:  d = sum_j [(s_j + d_j)(s_u + d_u)^j - s_j s_u^j]
  divided difference sum_k c_k D_k(x, m), D_k(X, M) = sum_{i<k} X^i M^(k-1-i) (nonnegative coefficients), and
  its partial derivatives in X and M, likewise.
Vector-valued rows use Euclidean norms; d of a vector of columns is sqrt(sum d_i^2) (Minkowski).
Then A_l <= d / delta^l bounds the l-th normalised derivative (the coefficient of s'^l), uniformly.
All quantities are Arb balls; only upper endpoints are used.
"""
import sys, math
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, r'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
from flint import arb, arb_poly, fmpq, ctx


def U(x):
    return arb(x).upper() if not isinstance(x, arb) else x.upper()


class M:
    __slots__ = ('s', 'd')

    def __init__(self, s, d=0):
        self.s = U(s)
        self.d = U(d)

    def __add__(self, o):
        o = o if isinstance(o, M) else M(abs(arb(o)))
        return M(self.s + o.s, self.d + o.d)
    __radd__ = __add__

    def __sub__(self, o):          # majorants of a difference add
        return self.__add__(o)
    __rsub__ = __add__

    def __neg__(self):
        return self

    def __mul__(self, o):
        if not isinstance(o, M):
            c = abs(arb(o)).upper()
            return M(self.s * c, self.d * c)
        return M(self.s * o.s, self.s * o.d + o.s * self.d + self.d * o.d)
    __rmul__ = __mul__

    def fix(self, s):
        """replace the zeroth order by a better (tested) bound."""
        s = U(s)
        return M(s if s < self.s else self.s, self.d)

    def __repr__(self):
        return f'M(s={float(self.s.mid()):.4g}, d={float(self.d.mid()):.4g})'


INF = arb('inf')


def recip(x, m):
    m = arb(m).lower() if isinstance(m, arb) else arb(m)
    if not (x.d < m):
        return M(INF, INF)
    return M(1 / m, 1 / (m - x.d) - 1 / m)


def msqrt(x, mg):
    mg = arb(mg)
    if not (x.d <= mg * mg):
        return M(INF, INF)
    return M(x.s.sqrt(), mg - (mg * mg - x.d).sqrt())


def mexp(x, S):
    return M(S, U(S) * (x.d.exp() - 1))


def comp(coefs, u):
    """sum_j c_j u^j, c_j majorants."""
    p1 = arb_poly([c.s + c.d for c in coefs])
    p0 = arb_poly([c.s for c in coefs])
    t1, t0 = u.s + u.d, u.s
    return M(p0(t0), p1(t1) - p0(t0))


def _D(X, Mv, n, kind):
    """values D_k (kind 0), dD_k/dX (kind 1), dD_k/dM (kind 2) for k < n, at positive reals."""
    D = [arb(0)] * n
    DX = [arb(0)] * n
    DM = [arb(0)] * n
    mp_ = arb(1)       # M^k
    mpm = arb(0)       # k M^(k-1)
    for k in range(n - 1):
        D[k + 1] = X * D[k] + mp_
        DX[k + 1] = D[k] + X * DX[k]
        DM[k + 1] = X * DM[k] + mpm
        mpm = (k + 1) * mp_
        mp_ = mp_ * Mv
    return (D, DX, DM)[kind]


def divd(coefs, x, m, kind=0):
    """majorant of sum_k c_k D_k(x, m) (kind 0), of its X-derivative (1) or M-derivative (2)."""
    n = len(coefs)
    D1 = _D(x.s + x.d, m.s + m.d, n, kind)
    D0 = _D(x.s, m.s, n, kind)
    s0 = sum((c.s * v for c, v in zip(coefs, D0)), arb(0))
    s1 = sum(((c.s + c.d) * v for c, v in zip(coefs, D1)), arb(0))
    return M(s0, s1 - s0)


def vnorm(cols):
    """Euclidean combination of column majorants."""
    s = sum((c.s * c.s for c in cols), arb(0)).sqrt()
    d = sum((c.d * c.d for c in cols), arb(0)).sqrt()
    return M(s, d)


def poly_jet_sum(abscoefs, delta, rho=None):
    """for a polynomial with |coefficients| (list of arb) in the sampling variable: (sum |c_a|, sum |c_a|((1+delta)^a-1))."""
    s, d = arb(0), arb(0)
    f = arb(1)
    g = 1 + arb(delta)
    for c in abscoefs:
        s += c
        d += c * (f - 1)
        f = f * g
    return s.upper(), d.upper()
