"""Validated continuation of the doubling Epstein fixed point in the order d (Q-UNIQUE-CERT).

Taylor models in the Banach algebra
   A = { f = sum f_{nk} (x-1/2)^n t^k :  ||f|| = sum |f_{nk}| R^n TAU^k < inf },  t = d - d0,
(complex t in the closed disc |t| <= TAU; x in the disc |x-1/2| <= R).  A Taylor model is a pair
(polynomial with arb ball coefficients, err) = the set {p + e : ||e|| <= err}.  Every operation
returns a model whose set contains the exact result for all members of the arguments.

Unknown E = 1 + x*ut (so E(0)=1 exactly),  lam = -E(1),  q = lam^d,  w = E(q x),  G = w^d,
F(E) = E(G) + lam*E  (vanishes at x=0 identically),  Psi = F/x.
All inequalities in arb balls.  Import with sys.path including python-flint (pylibs).
"""
import sys
import os
PYLIBS = os.environ.get("FEIG_PYLIBS", "")
if PYLIBS and PYLIBS not in sys.path:
    sys.path.insert(0, PYLIBS)
from flint import arb, arb_poly, arb_mat, ctx
import numpy as np


class CF:  # global configuration
    pass


def setup(NX, KT, R, TAU, prec=192):
    ctx.prec = prec
    CF.NX, CF.KT, CF.S = NX, KT, 2 * NX
    CF.R, CF.TAU = arb(R), arb(TAU)
    CF.X0 = arb(1) / 2
    S = CF.S
    wR = [CF.R ** n for n in range(S)]
    wT = [CF.TAU ** k for k in range(2 * KT)]
    CF.W = [wR[i % S] * wT[i // S] for i in range(S * 2 * KT)]
    CF.RmX0 = CF.R - CF.X0


def ub(x):
    return x.abs_upper()


class TM:
    __slots__ = ("p", "e", "_n")

    def __init__(self, p, e=None):
        self.p = p
        self.e = arb(0) if e is None else e
        self._n = None

    def pnorm(self):
        if self._n is None:
            s = arb(0)
            W = CF.W
            for i, c in enumerate(self.p.coeffs()):
                if not c.is_zero():
                    s += ub(c) * W[i]
            self._n = ub(s)
        return self._n

    def norm(self):
        return ub(self.pnorm() + self.e)


def tm_zero():
    return TM(arb_poly([]))


def tm_const(c):
    return TM(arb_poly([arb(c)]))


def tm_t(tc):
    """t-only model from list/arb_poly of t-coefficients."""
    if isinstance(tc, arb_poly):
        tc = tc.coeffs()
    S = CF.S
    cs = [arb(0)] * (S * len(tc))
    for k, c in enumerate(tc):
        cs[S * k] = c
    return TM(arb_poly(cs))


def add(a, b):
    return TM(a.p + b.p, ub(a.e + b.e))


def sub(a, b):
    return TM(a.p - b.p, ub(a.e + b.e))


def neg(a):
    return TM(-a.p, a.e)


def smul(a, c):
    c = arb(c)
    return TM(a.p * c, ub(a.e * ub(c)))


def addc(a, c):
    return TM(a.p + arb_poly([arb(c)]), a.e)


def adde(a, err):
    return TM(a.p, ub(a.e + err))


def mul(a, b):
    P = a.p * b.p
    cs = P.coeffs()
    S, NX, KT, W = CF.S, CF.NX, CF.KT, CF.W
    lim = S * KT
    keep = [arb(0)] * lim
    drop = arb(0)
    for i, c in enumerate(cs):
        if c.is_zero():
            continue
        if i < lim and (i % S) < NX:
            keep[i] = c
        else:
            drop += ub(c) * W[i]
    err = drop + a.e * b.pnorm() + b.e * a.pnorm() + a.e * b.e
    return TM(arb_poly(keep), ub(err))


def ulist(v):
    """list over n of list over k of arb (t-coefficients of u^n)."""
    S, NX, KT = CF.S, CF.NX, CF.KT
    L = [[arb(0)] * KT for _ in range(NX)]
    for i, c in enumerate(v.p.coeffs()):
        n, k = i % S, i // S
        if n < NX:
            L[n][k] = c
    return L


def fromu(L, e=None):
    S, KT = CF.S, CF.KT
    cs = [arb(0)] * (S * KT)
    for n, row in enumerate(L):
        for k, c in enumerate(row):
            cs[n + S * k] = c
    return TM(arb_poly(cs), e)


def tnorm(row):
    """norm in t-weights of a list of t-coefficients."""
    s = arb(0)
    for k, c in enumerate(row):
        s += ub(c) * CF.TAU ** k
    return ub(s)


def divx(v):
    """v/x for v vanishing at x=0 (u=-1/2); lemma: ||s/x|| <= ||s||/(R-1/2) for s = rem + err."""
    L = ulist(v)
    NX, KT = CF.NX, CF.KT
    a = -CF.X0
    N = NX - 1
    b = [None] * N
    cur = L[N]
    b[N - 1] = cur
    for n in range(N - 1, 0, -1):
        cur = [L[n][k] + a * cur[k] for k in range(KT)]
        b[n - 1] = cur
    rem = [L[0][k] + a * cur[k] for k in range(KT)]
    e = (tnorm(rem) + v.e) / CF.RmX0
    b.append([arb(0)] * KT)
    return fromu(b, ub(e))


def psi1(theta):
    """sup_{n>=1} n theta^(n-1) (upper bound), theta < 1 an arb upper bound."""
    th = ub(theta)
    m = int(float(th / (1 - th))) + 3
    best = arb(0)
    for n in range(1, m + 1):
        v = n * th ** (n - 1)
        if v > best:
            best = v
    return ub(best)


# ---------------------------------------------------------------- log / exp / power
def tm_log(w, tol=1e-22):
    w0 = w.p.coeffs()[0].mid()
    delta = smul(sub(w, tm_const(w0)), arb(1) / w0)
    nd = delta.norm()
    if not (nd < 0.7):
        raise ValueError("log: ||delta|| not small: %s" % nd)
    res = tm_zero()
    pw = delta
    m = 1
    while True:
        res = add(res, smul(pw, arb(1) / m if m % 2 else -arb(1) / m))
        tail = ub(nd ** (m + 1) / ((m + 1) * (1 - nd)))
        if tail < tol:
            break
        pw = mul(pw, delta)
        m += 1
    res = adde(res, tail)
    return addc(res, w0.log())


def tm_exp(z, tol=1e-22):
    import math
    z0 = z.p.coeffs()[0].mid()
    zz = sub(z, tm_const(z0))
    nz = zz.norm()
    res = tm_const(1)
    pw = tm_const(1)
    m = 1
    while True:
        pw = smul(mul(pw, zz), arb(1) / m)
        res = add(res, pw)
        if not (nz < (m + 2) / 2.0):
            m += 1
            continue
        tail = ub(nz ** (m + 1) / arb(math.factorial(m + 1)) * 2)
        if tail < tol:
            break
        m += 1
    res = adde(res, tail)
    return smul(res, z0.exp())


def tm_powd(Lw, dtm):
    return tm_exp(mul(dtm, Lw))


# ---------------------------------------------------------------- the state for ubar
class State:
    pass


def build(ubl, d0, r, Nu):
    """ubl: list (n=0..Nu) of lists (k) of arb: coefficients of ubar.  r: bound of eta (arb).
    Returns State with TMs."""
    S_ = State()
    S_.r = r
    S_.Nu = Nu
    x0 = CF.X0
    KT = CF.KT
    X = TM(arb_poly([x0, 1]))  # x = x0 + u  (u at index 1)
    S_.X = X
    d = tm_t([d0, arb(1)])
    S_.d = d
    # tilde-u as model (exact poly + err r)
    L = [[arb(0)] * KT for _ in range(CF.NX)]
    for n in range(Nu + 1):
        for k, c in enumerate(ubl[n]):
            L[n][k] = c
    ut = fromu(L, r)
    S_.ut = ut
    E = addc(mul(X, ut), 1)
    S_.E = E
    # lam = -E(1) = -1 - ut(1)
    u1 = tm_zero()
    row = [arb(0)] * KT
    for n in range(Nu + 1):
        for k in range(KT):
            row[k] = row[k] + ubl[n][k] * (arb(1) / 2) ** n
    u1 = adde(tm_t(row), r)
    lam = neg(addc(u1, 1))
    S_.lam = lam
    Ll = tm_log(lam)
    S_.Ll = Ll
    q = tm_exp(mul(d, Ll))
    S_.q = q
    Q = mul(q, X)
    S_.Q = Q
    S_.EQ, S_.EpQ = Eeval(S_, ubl, Q)
    S_.w = S_.EQ
    Lw = tm_log(S_.w)
    S_.Lw = Lw
    S_.G = tm_powd(Lw, d)
    dm1 = addc(d, -1)
    S_.wd1 = tm_exp(mul(dm1, Lw))
    S_.lamd1 = tm_exp(mul(dm1, Ll))
    S_.EG, S_.EpG = Eeval(S_, ubl, S_.G)
    return S_


def comp_u(S_, ubl, Y, deriv=False):
    """sum_n ubar_n(t) (Y-x0)^n (or its x-derivative) plus err for eta."""
    Z = addc(Y, -CF.X0)
    nz = Z.norm()
    theta = nz / CF.R
    if not (theta < 1):
        raise ValueError("composition argument leaves disc: theta=%s" % theta)
    Nu = S_.Nu
    if not deriv:
        acc = tm_t(ubl[Nu])
        for n in range(Nu - 1, -1, -1):
            acc = add(mul(acc, Z), tm_t(ubl[n]))
        return adde(acc, S_.r)
    else:
        acc = smul(tm_t(ubl[Nu]), Nu)
        for n in range(Nu - 1, 0, -1):
            acc = add(mul(acc, Z), smul(tm_t(ubl[n]), n))
        return adde(acc, ub(psi1(theta) / CF.R * S_.r))


def Eeval(S_, ubl, Y):
    """E(Y) = 1 + Y ut(Y);  E'(Y) = ut(Y) + Y ut'(Y)."""
    a = comp_u(S_, ubl, Y)
    b = comp_u(S_, ubl, Y, True)
    EY = addc(mul(Y, a), 1)
    EpY = add(a, mul(Y, b))
    return EY, EpY


def residual(S_):
    F = add(S_.EG, mul(S_.lam, S_.E))
    return divx(F)


# ---------------------------------------------------------------- Jacobian columns, approximate inverse
def utm(n):
    return TM(arb_poly([arb(0)] * n + [arb(1)]))


def columns(S_, Nc):
    """list of TMs: Psi'(E) u^n  = lam u^n + (K_n)/x, n = 0..Nc (E = Ebar + eta symbolic)."""
    x0 = CF.X0
    ZG = addc(S_.G, -x0)
    ZQ = addc(S_.Q, -x0)
    dwd1 = mul(S_.d, S_.wd1)
    T1 = mul(mul(dwd1, S_.EpG), S_.Q)
    Cx = mul(mul(mul(mul(S_.d, dwd1), S_.lamd1), mul(S_.EpG, S_.EpQ)), S_.X) if False else \
        mul(mul(mul(S_.d, dwd1), mul(S_.lamd1, mul(S_.EpG, S_.EpQ))), S_.X)
    B = add(S_.E, Cx)
    S_.dwd1, S_.T1, S_.B, S_.ZG, S_.ZQ = dwd1, T1, B, ZG, ZQ
    cols = []
    pg = tm_const(1)
    pq = tm_const(1)
    for n in range(Nc + 1):
        K = sub(add(mul(S_.G, pg), mul(T1, pq)), smul(B, (arb(1) / 2) ** n))
        cols.append(add(mul(S_.lam, utm(n)), divx(K)))
        pg = mul(pg, ZG)
        pq = mul(pq, ZQ)
    return cols


def make_A0(cols, Nc):
    M = np.zeros((Nc + 1, Nc + 1))
    for n, col in enumerate(cols):
        L = ulist(col)
        for m in range(Nc + 1):
            M[m, n] = float(L[m][0].mid())
    return np.linalg.inv(M)


def series_inv_float(lamcoef, KT):
    a = np.array([float(c.mid()) for c in lamcoef] + [0.0] * KT)[:KT]
    b = np.zeros(KT)
    b[0] = 1.0 / a[0]
    for k in range(1, KT):
        b[k] = -sum(a[j] * b[k - j] for j in range(1, k + 1)) / a[0]
    return b


class Ainv:
    pass


def make_A(A0f, Nc, lam_tm):
    A = Ainv()
    A.Nc = Nc
    A.A0 = arb_mat(Nc + 1, Nc + 1, [arb(float(A0f[i, j])) for i in range(Nc + 1) for j in range(Nc + 1)])
    lc = ulist(lam_tm)[0]
    b = series_inv_float(lc, CF.KT)
    A.Linv = tm_t([arb(float(x)) for x in b])
    R = CF.R
    op0 = arb(0)
    for n in range(Nc + 1):
        s = arb(0)
        for m in range(Nc + 1):
            s += ub(A.A0[m, n]) * R ** m
        v = s / R ** n
        if v > op0:
            op0 = v
    A.op0 = ub(op0)
    A.opL = A.Linv.norm()
    A.op = A.op0 if A.op0 > A.opL else A.opL
    return A


def applyA(A, v):
    L = ulist(v)
    Nc, KT, NX = A.Nc, CF.KT, CF.NX
    V = arb_mat(Nc + 1, KT, [L[n][k] for n in range(Nc + 1) for k in range(KT)])
    W = A.A0 * V
    rows = [[W[m, k] for k in range(KT)] for m in range(Nc + 1)] + [[arb(0)] * KT for _ in range(NX - Nc - 1)]
    P = fromu(rows)
    tail = [[arb(0)] * KT for _ in range(Nc + 1)] + [L[n] for n in range(Nc + 1, NX)]
    T = mul(A.Linv, fromu(tail))
    out = add(P, T)
    return adde(out, ub(v.e * A.op))


def zbound(S_, Nc, A, cols):
    """sup over n of ||(I - A Psi') u^n|| / R^n for the symbolic ball, columns n<=Nc and tail n>Nc."""
    R = CF.R
    zc = arb(0)
    zlist = []
    for n, col in enumerate(cols):
        res = sub(utm(n), applyA(A, col))
        z = ub(res.norm() / R ** n)
        zlist.append(z)
        if z > zc:
            zc = z
    # tail n = Nc+1
    one = tm_const(1)
    eL = sub(one, mul(A.Linv, S_.lam)).norm()
    thG = S_.ZG.norm() / R
    thQ = S_.ZQ.norm() / R
    n = Nc + 1
    nG = S_.G.norm()
    nT1 = S_.T1.norm()
    nB = S_.B.norm()
    kn = nG * thG ** n + nT1 * thQ ** n + nB * (1 / (2 * R)) ** n
    tail = ub(eL + A.op * kn / CF.RmX0)
    return ub(zc if zc > tail else tail), zlist, tail, thG, thQ


def newton_step(ubl, d0, Nu, A0f=None, A=None):
    """one quasi-Newton step ubar <- ubar - A0 Psi(ubar) (midpoints); returns new ubl, residual norm"""
    S_ = build(ubl, d0, arb(0), Nu)
    Psi = residual(S_)
    return S_, Psi


def newton(ubl, d0, Nu, iters=40, tol=1e-40, verbose=True, A0f=None):
    """quasi-Newton on ubar (exact-float coefficients).  Returns ubl, A0f."""
    KT = CF.KT
    for it in range(iters):
        S_ = build(ubl, d0, arb(0), Nu)
        Psi = residual(S_)
        if A0f is None:
            cols = columns(S_, Nu)
            A0f = make_A0(cols, Nu)
        A0 = arb_mat(Nu + 1, Nu + 1, [arb(float(A0f[i, j])) for i in range(Nu + 1) for j in range(Nu + 1)])
        L = ulist(Psi)
        V = arb_mat(Nu + 1, KT, [L[n][k] for n in range(Nu + 1) for k in range(KT)])
        D = A0 * V
        nrm_d = arb(0)
        for n in range(Nu + 1):
            for k in range(KT):
                ubl[n][k] = (ubl[n][k] - D[n, k]).mid()
                nrm_d += ub(D[n, k]) * CF.R ** n * CF.TAU ** k
        pn = Psi.norm()
        if verbose:
            print("it", it, "||Psi||", float(pn), "step", float(nrm_d), flush=True)
        if nrm_d < tol:
            break
    return ubl, A0f
