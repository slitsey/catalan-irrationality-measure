"""Check of the two bounds psi < .98 and I_Psi < .58 of Section 7.1 (Proposition pr:dscert).

Domain: 0 < eps <= 1/2 and eps/1.8 <= lambda <= min(.3, sqrt(.21 eps)).
With ebar = eps/(1+eps), nu = 1/(1+eps), u = eps/lambda <= 1.8 and
  k = 1 + nu*(1/(1+lambda) + u)/(1 - .699 lambda),
  g(a) = int_0^1 t/(1-a t) dt = -1/a - log(1-a)/a^2   (increasing in a),
  psi(x) = 1.066 ebar (k g(lambda(1-lambda x)) + 5 lambda/2),
  I = lambda[.335 + 3.685 lambda/2 - .85 lambda(1/2 - lambda/3) + int_0^1 x psi(x) dx + .565 + (2.51 lambda^2 + .101)/3].
The script covers the domain by boxes in (eps, lambda), bisecting until, on each box, interval upper
bounds give psi(x) < .98 for all x and I < .58.  On a box, a = lambda(1-lambda x) is largest at the
largest lambda (lambda <= .3 < 1/2) and decreasing in x, so int x psi is bounded by an upper Riemann sum
with 256 cells evaluated at left endpoints.  All arithmetic is mpmath interval arithmetic (mpmath.iv), and
every comparison is a comparison of interval upper bounds.  Prints PASS and the largest bounds; exits 1 on failure."""
import os, sys
if os.environ.get('FEIG_PYLIBS'): sys.path.insert(0, os.environ['FEIG_PYLIBS'])
from mpmath import iv, mpf
iv.dps = 30
def up(x): return mpf(x.b)
def C(v): return iv.mpf(v)
def g(a):  # a interval >0
    return -1/a - iv.log(1-a)/a**2
M = 256
def box(e0, e1, l0, l1):
    e = iv.mpf([e0, e1]); lam = iv.mpf([l0, l1])
    ebar_hi = iv.mpf(e1)/(1+iv.mpf(e1))
    nu_hi = 1/(1+iv.mpf(e0))
    u_hi = C(min(mpf('1.8'), up(iv.mpf(e1)/iv.mpf(l0))))
    S_hi = up((1/(1+iv.mpf(l0)) + u_hi)/(1-C('.699')*iv.mpf(l1)))
    k_hi = C(1 + up(nu_hi)*S_hi)
    L = iv.mpf(l1)
    psi0 = up(C('1.066')*ebar_hi*(k_hi*g(L) + 5*L/2))     # largest value (x=0)
    s = iv.mpf(0)
    for i in range(M):
        x0 = iv.mpf(i)/M; x1 = iv.mpf(i+1)/M
        p = C('1.066')*ebar_hi*(k_hi*g(L*(1-L*x0)) + 5*L/2)
        s += x1*p/M
    ix = up(s)
    brk = lam*(C('.335') + C('3.685')*lam/2 - C('.85')*lam*(C('.5')-lam/3) + C('.565') + (C('2.51')*lam**2 + C('.101'))/3) + iv.mpf(l1)*ix
    return psi0, up(brk)
def lam_range(e0, e1):
    lo = mpf(e0)/mpf('1.8'); hi = min(mpf('.3'), up(iv.sqrt(C('.21')*iv.mpf(e1))))
    return lo, hi
worst = [0, 0]; nbox = 0
stack = []
n = 1000
for i in range(n):
    e0 = mpf(i)/(2*n); e1 = mpf(i+1)/(2*n)
    if e0 == 0: e0 = mpf('1e-30')
    lo, hi = lam_range(e0, e1)
    stack.append((e0, e1, lo, hi))
while stack:
    e0, e1, l0, l1 = stack.pop()
    if l1 <= l0: continue
    p, I = box(e0, e1, l0, l1)
    if p < mpf('.98') and I < mpf('.58'):
        nbox += 1; worst[0] = max(worst[0], p); worst[1] = max(worst[1], I); continue
    if e1 - e0 < mpf('1e-6'):
        print('FAIL', e0, e1, l0, l1, p, I); sys.exit(1)
    em = (e0+e1)/2; lm = (l0+l1)/2
    for a, b in ((e0, em), (em, e1)):
        lo, hi = lam_range(a, b); lo = max(lo, l0); hi = min(hi, l1)
        if hi > lo:
            stack += [(a, b, lo, min(lm, hi)), (a, b, max(lm, lo), hi)]
print('PASS boxes', nbox, 'max psi bound', float(worst[0]), 'max I_Psi bound', float(worst[1]))
