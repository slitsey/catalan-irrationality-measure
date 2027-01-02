"""A priori version of the third-order (Bol) criterion of PROOF.md Checkpoint 12 (Theorem C).
bound(d,lam,...) evaluates the explicit bounds as functions of (d,lambda).
Float exploration:            py theoremC.py scan
Rigorous check (ball arithmetic, python-flint arb; set PYTHONPATH to work/pylibs):
                              py theoremC.py cert d_lo d_hi
The rigorous check covers every (d,lambda) with d_lo <= d <= d_hi, 1/20 <= lambda <= 17/40 by boxes; each box is either
excluded (A <= 1, or A >= 1 + .415 eps-bar, or A > Aup with N convex) or passes the criterion total < margin."""
import sys, math

def bound(d, lam, exp, log, absup, R):
    eb = 1 - 1/d; eps = d - 1
    q = exp(d*log(lam))
    A = (1 + lam)*d*q/lam                 # A = Psi'(1) = (1+lam) d lam^(d-1)
    D = 1/(1 - lam) + A - 1               # Delta(r) <= D on [1-lam,1]
    t0 = q*exp(R(83,100)*eb)
    N1a = lam*eb*D/(1 - t0)
    t = q*exp(N1a)                        # sup tau' <= t, and tau(x) <= t x
    den = 1 - t - lam*lam/(1 - q)
    N1 = lam*eb*(D - lam*A/(1 - q))/den   # N <= N(1) <= N1
    n = lam*eb*D                          # 0 < tau''/tau' <= n
    Np = (n*t*N1 + lam*lam*eb*D*D)/(1 - lam*lam - t*t)      # 0 < N' <= Np
    S = lam*lam*(Np + eb*(1 - eb/2)*D*D)  # 0 < S tau <= S
    n1 = lam*lam*(Np + eb*D*D)            # 0 < n' <= n1
    Npp = (3*t*n*t*Np + t*(n1 + n*n)*N1 + lam**3*eb*D*(2*D*D + Np + N1*N1))/(1 - lam**3 - t**3)   # |N''| <= Npp
    conv = eb*(2 - 3*N1) - Npp            # conv >= 0 implies N'' >= 0 on [0,1]
    Fden = 1 - N1/3 - lam*(eb*A - N1)/(6*(1 - q))
    Aup = 1/Fden                          # N convex and Fden > 0 imply A <= Aup
    S1 = lam**3*(Npp + N1*Np + eb*(2 - eb)*D**3)            # |(S tau)'| <= S1
    e3 = Npp + 2*Np                       # |e'''| <= max(e3, N1^2)
    c = eps*(1 + lam)/lam
    g_hi = (1 + lam)*eps*A/(1 - q); g_lo = (1 + lam)*(eps*A - d*N1)/(1 - q)
    n0_hi = lam*eb*A; n0_lo = lam*(eb*A - N1)
    m = (2 + c)/((1 + c)*(3 + c)); rho = 1/((1 + c)*(3 + c))
    g_lo_pos = g_lo
    kg = R(1,2) - (1 + c/2)*m; kn = (1 + c/2)*m
    cand = [lam - q + gg*kg - nn*kn for gg in (g_lo, g_hi) for nn in (n0_lo, n0_hi)]
    dev = absup(cand)                     # |a0 - b m| <= dev (linear in g and n(0))
    bmax = (n0_hi + g_hi)*(1 + c/2)
    D2 = 1 - dev - bmax*rho
    b2 = ((lam + g_hi/6) + (n0_hi + g_hi)*(R(1,2) + c/6)/(1 + c))/D2
    b1 = ((R(1,2) + c/6) + (1 + c/2)*b2)/(1 + c)
    kap = d*(1 + lam)*(R(1,3) + b2/2)/(lam*(1 + c))
    tr = 1 + (A - 1)*t                    # tau/tau' <= tr x
    Y0 = tr*(b1 + b2*t/2 + t*t/6)
    Y1 = b1 + b2*t + t*t/2 + n*Y0
    total = 2*S*Y1 + S1*Y0 + kap*e3
    margin = 1 - lam*lam - t*t
    pos = [1 - t0, den, 1 - lam**3 - t**3, 2 - 3*N1, margin, D2, 2*Np - N1*N1, g_lo_pos]   # all must be > 0
    return dict(Fden=Fden, A=A, eb=eb, total=total, margin=margin, pos=pos, conv=conv, Aup=Aup,
                parts=(2*S*Y1, S1*Y0, kap*e3, b1, b2, kap), N1=N1)

def scan():
    for d in [1.25, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 2.0]:
        worst = 0; info = None; lams = []
        for i in range(500, 4250):
            lam = i/10000
            r = bound(d, lam, math.exp, math.log, lambda L: max(abs(v) for v in L), lambda p, q: p/q)
            if not (1 < r['A'] < 1 + .415*r['eb']): continue
            if r['conv'] >= 0 and r['pos'][1] > 0 and r['Fden'] > 0 and r['A'] > r['Aup']: continue
            lams.append(lam)
            ratio = 9.99 if (min(r['pos']) <= 0) else r['total']/r['margin']
            if ratio > worst: worst = ratio; info = (lam,) + r['parts'] + (r['conv'],)
        print('d=%g window [%.4f,%.4f] worst ratio %.3f at lam=%.4f parts %.3f %.3f %.3f b1=%.3f b2=%.3f kap=%.3f conv=%.3f' % ((d, lams[0], lams[-1], worst) + info))

def cert(d_lo, d_hi):
    from fractions import Fraction as F
    from flint import arb, ctx
    ctx.prec = 100
    def ball(a, b):   # arb ball containing [a,b], a,b Fractions
        A = arb(a.numerator)/arb(a.denominator); B = arb(b.numerator)/arb(b.denominator)
        return A.union(B)
    def absup(L):
        m = abs(L[0])
        for v in L[1:]: m = m.max(abs(v))
        return m
    stack = [(F(d_lo), F(d_hi), F(1, 20), F(17, 40))]
    npass = nexcl = 0; worst = 0.0; minw = 1.0
    while stack:
        d0, d1, l0, l1 = stack.pop()
        d = ball(d0, d1); lam = ball(l0, l1)
        ok = False
        try:
            r = bound(d, lam, lambda v: v.exp(), lambda v: v.log(), absup, lambda p, q: arb(p)/q)
            A = r['A']; eb = r['eb']
            if A <= 1 or A >= 1 + arb(415)/1000*eb:
                ok = True; nexcl += 1
            elif all(p > 0 for p in r['pos'][:5]):
                if r['conv'] >= 0 and r['Fden'] > 0 and A > r['Aup']:
                    ok = True; nexcl += 1
                elif all(p > 0 for p in r['pos']) and r['total'] < r['margin']:
                    ok = True; npass += 1
                    worst = max(worst, float((r['total']/r['margin']).upper()))
        except (ZeroDivisionError, ValueError):
            ok = False
        if not ok:
            if (d1 - d0) < F(1, 10**6) and (l1 - l0) < F(1, 10**6):
                print('FAIL at box d in [%s,%s], lambda in [%s,%s]' % (float(d0), float(d1), float(l0), float(l1))); return False
            if (d1 - d0)*4 > (l1 - l0):
                dm = (d0 + d1)/2; stack += [(d0, dm, l0, l1), (dm, d1, l0, l1)]
            else:
                lm = (l0 + l1)/2; stack += [(d0, d1, l0, lm), (d0, d1, lm, l1)]
        else:
            minw = min(minw, float(l1 - l0))
    print('PASS: d in [%s, %s], lambda in [1/20, 17/40]: %d boxes excluded, %d boxes pass the criterion, largest total/margin %.4f, smallest lambda-width %.2e' % (d_lo, d_hi, nexcl, npass, worst, minw))
    return True

if __name__ == '__main__':
    if sys.argv[1] == 'scan': scan()
    elif sys.argv[1] == 'cert': cert(sys.argv[2], sys.argv[3])
