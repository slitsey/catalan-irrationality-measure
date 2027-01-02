"""Theorem D (PROOF.md, Checkpoint 18): the third-order criterion of Theorem C with the phase kept in the
row solution.  Rigorous check with python-flint balls (set PYTHONPATH to work/pylibs):
    py theoremD.py d_lo d_hi
Covers every (d, lambda, theta, N(1)) with N(1) in its a priori interval and d_lo <= d <= d_hi, 1/20 <= lambda <= 17/40, 0 <= theta <= 3.1416.
A (d,lambda) box is excluded if A <= 1, or A >= 1 + .415 eps-bar, or (N convex certified and A > Aup);
otherwise the closing inequality must hold on it for every theta box."""
import sys
from fractions import Fraction as F
from flint import arb, acb, ctx
ctx.prec = 80
M = 16      # quadrature cells for the L^1 norms of the kernels

def ball(a, b):
    return (arb(a.numerator)/arb(a.denominator)).union(arb(b.numerator)/arb(b.denominator))

def real_data(d, lam):
    eb = 1 - 1/d; eps = d - 1
    q = (d*lam.log()).exp()
    A = (1 + lam)*d*q/lam
    D = 1/(1 - lam) + A - 1
    t0 = q*(arb(83)/100*eb).exp()
    N1a = lam*eb*D/(1 - t0)
    t = q*N1a.exp()
    den = 1 - t - lam*lam/(1 - q)
    N1 = lam*eb*(D - lam*A/(1 - q))/den                  # N(1) <= N1
    N1lo = lam*eb/((1 - lam)*(1 + lam))                  # N(1) >= N1lo
    n = lam*eb*D
    Np = (n*t*N1 + lam*lam*eb*D*D)/(1 - lam*lam - t*t)
    S = lam*lam*(Np + eb*(1 - eb/2)*D*D)
    n1 = lam*lam*(Np + eb*D*D)
    Npp = (3*t*n*t*Np + t*(n1 + n*n)*N1 + lam**3*eb*D*(2*D*D + Np + N1*N1))/(1 - lam**3 - t**3)
    conv = eb*(2 - 3*N1) - Npp
    Fden = 1 - N1/3 - lam*(eb*A - N1)/(6*(1 - q))
    S1 = lam**3*(Npp + N1*Np + eb*(2 - eb)*D**3)
    e3 = Npp + 2*Np
    margin = 1 - lam*lam - t*t
    pos3 = [1 - t0, den, 1 - lam**3 - t**3, 2 - 3*N1, margin]
    pos = pos3 + [2*Np - N1*N1]
    return dict(eb=eb, eps=eps, q=q, A=A, t=t, N1=N1, N1lo=N1lo, n=n, S=S, S1=S1, e3=e3, conv=conv,
                Fden=Fden, margin=margin, pos3=pos3, pos=pos, tr=1 + (A - 1)*t)

def l1(p):
    """upper bound for int_0^1 |g + a u + b u^2| du, p = (g, a, b) acb"""
    g, a, b = p
    s = arb(0)
    for i in range(M):
        u = arb(2*i + 1)/(2*M)
        s += abs(g + a*u + b*u*u)
    return s/M + (abs(a) + 2*abs(b))/(4*M)

def closing(d, lam, r, th, Nb):
    eps = r['eps']; q = r['q']; A = r['A']; t = r['t']
    g = (1 + lam)*(eps*A - d*Nb)/(1 - q)
    n0 = lam*(r['eb']*A - Nb)
    c = eps*(1 + lam)/lam
    mu = acb(th.cos(), th.sin())
    zeta = 1/(mu - 2 - c)
    Den = mu + lam - q + g/2 + (n0 + g)*(1 + c/2)*zeta
    if not (abs(Den) > 0): return None
    z1 = (acb(0), acb(1), acb(c/2)); z2 = (acb(-lam), acb(0), acb(-g/2))
    k2 = tuple((z2[i] - (n0 + g)*zeta*z1[i])/Den for i in range(3))
    k1 = tuple(zeta*(z1[i] + (1 + c/2)*k2[i]) for i in range(3))
    kk = (k1[0] + k2[0]/2, k1[1] + k2[1]/2, k1[2] + k2[2]/2 + arb(1)/2)
    I1 = l1(k1); I2 = l1(k2); Ik = l1(kk)
    Y0 = r['tr']*(I1 + t*I2/2 + t*t/6)
    Y1 = I1 + t*I2 + t*t/2 + r['n']*Y0
    total = 2*r['S']*Y1 + r['S1']*Y0 + d*(1 + lam)/lam*Ik*r['e3']
    return total

def theta_ok(d, lam, r):
    # N(1) = N1lo + v (N1 - N1lo), v in [0,1]; boxes in (theta, v)
    stack = [(F(0), F(31416, 10000), F(0), F(1))]
    worst = 0.0; nb = 0
    while stack:
        a, b, v0, v1 = stack.pop()
        Nb = r['N1lo'] + ball(v0, v1)*(r['N1'] - r['N1lo'])
        tot = closing(d, lam, r, ball(a, b), Nb)
        if tot is not None and tot < r['margin']:
            nb += 1; worst = max(worst, float((tot/r['margin']).upper()))
        else:
            if b - a < F(1, 40) and v1 - v0 < F(1, 40): return None
            if (b - a) > 3*(v1 - v0):
                m = (a + b)/2; stack += [(a, m, v0, v1), (m, b, v0, v1)]
            else:
                m = (v0 + v1)/2; stack += [(a, b, v0, m), (a, b, m, v1)]
    return worst, nb

def cert(d_lo, d_hi):
    stack = [(F(d_lo), F(d_hi), F(1, 20), F(17, 40))]
    nexcl = npass = nth = 0; worst = 0.0
    while stack:
        d0, d1, l0, l1_ = stack.pop()
        d = ball(d0, d1); lam = ball(l0, l1_)
        ok = False
        try:
            r = real_data(d, lam)
            A = r['A']
            if A <= 1 or A >= 1 + arb(415)/1000*r['eb']:
                ok = True; nexcl += 1
            elif all(p > 0 for p in r['pos3']):
                if r['conv'] >= 0 and r['Fden'] > 0 and A > 1/r['Fden']:
                    ok = True; nexcl += 1
                elif all(p > 0 for p in r['pos']):
                    res = theta_ok(d, lam, r)
                    if res is not None:
                        ok = True; npass += 1; nth += res[1]; worst = max(worst, res[0])
        except (ZeroDivisionError, ValueError):
            ok = False
        if not ok:
            if (d1 - d0) < F(1, 10**5) and (l1_ - l0) < F(1, 10**5):
                print('FAIL at box d in [%s,%s], lambda in [%s,%s]' % (float(d0), float(d1), float(l0), float(l1_))); return False
            if (d1 - d0)*4 > (l1_ - l0):
                dm = (d0 + d1)/2; stack += [(d0, dm, l0, l1_), (dm, d1, l0, l1_)]
            else:
                lm = (l0 + l1_)/2; stack += [(d0, d1, l0, lm), (d0, d1, lm, l1_)]
    print('PASS: d in [%s, %s], lambda in [1/20, 17/40], theta in [0, 3.1416]: %d (d,lambda) boxes excluded, %d pass (%d (theta, N(1)) boxes), largest total/margin %.4f' % (d_lo, d_hi, nexcl, npass, nth, worst))
    return True

if __name__ == '__main__':
    cert(sys.argv[1], sys.argv[2])
