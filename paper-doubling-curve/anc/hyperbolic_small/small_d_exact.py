"""Exact rational check of the constants in Theorem B (PROOF.md, Checkpoint 11).
Usage: py small_d_exact.py            (d0 = 5/4 and d0 = 6/5)
Every comparison is between Fractions; no floating point is used in a comparison."""
from fractions import Fraction as F
def check(p,k,Lam):
    # d0 = 1 + 1/k = p/k with p = k+1
    d0=F(p,k); assert p==k+1
    eb=1-1/d0; eps=d0-1
    c415=F(415,1000); c83=F(83,100)
    # (i) Lambda < 9/25 < 1/e and phi(d0,Lambda) >= 0, i.e. ((1+Lam) d0)^k * Lam >= (1+.415 eb)^k
    assert Lam<F(9,25)
    assert ((1+Lam)*d0)**k*Lam >= (1+c415*eb)**k
    A0=1+c415*eb
    x=c83*eb; assert 0<x<1
    t0=Lam*(1+x+x*x)                 # e^x <= 1+x+x^2 on [0,1]
    Dm=1/(1-Lam)+A0-1
    assert t0<1 and Lam*Lam+t0*t0<1
    K1=eb*Dm/(1-t0)                  # N(1) <= lambda K1
    nh=eb*Dm                         # tau''/tau' <= lambda nh
    k1=Dm/(1-t0)
    k1p=(nh*t0*Lam*k1+Lam*Dm*Dm)/(1-Lam*Lam-t0*t0)   # sup N' <= lambda eb k1p
    m2=Lam*Lam*(Lam*eb*k1p+eb*(1-eb/2)*Dm*Dm)
    term1=Lam*nh*(1+t0)
    term2=m2*(1+(A0-1)*t0)*(1+t0/2)
    term3=eps*(k1+k1p)/(1/(1+Lam)+eps/Lam)
    a=1-Lam-t0
    tot=term1+term2+term3
    print('d0=%s Lambda=%s: t0<=%.5f Dm<=%.5f terms %.5f %.5f %.5f sum=%.5f  1-Lambda-t0=%.5f  ratio=%.4f  %s'%(
        d0,Lam,t0,Dm,term1,term2,term3,tot,a,tot/a,'PASS' if tot<a else 'FAIL'))
    return tot<a
check(5,4,F(6,25))
check(6,5,F(43,200))
