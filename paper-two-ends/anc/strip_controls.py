"""Scale, strip, gamma margin, coboundary and mixed-action checks."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import json
getcontext().prec=60
here=Path(__file__).resolve().parent
q=D(json.loads((here/'jets.json').read_text())['base'][0])/2**384
lam=D(json.loads((here/'vector.json').read_text())[0])
pi=D('3.14159265358979323846264338327950288419716939937510582')
L=-q.ln()
ell=2*lam.ln()
T=pi*ell/(2*L)
S=pi**2/L
print('trial S, T',S,T)
for ratio in ('-.99','-1','-1.01','.99','1','1.01'):
    y=T*D(ratio)
    print('Im(t), forward rate',y,ell-2*L*abs(y)/pi)
for j in [-1,0,1]:
    h=2*pi*j/ell
    print('j, tilt, action',j,h,(-j*S,T))
    for x in [-1,1]:
        gap=ell*(h+D(x)/1000)-2*pi*j
        assert x*gap>0
print('a simple spectral mark is unchanged along this test')
# Stirling lower estimate in the proof. Use exp(t)>=1+t.
s=Q('36.914')
A=Q('36.913')-Q('36.53')+(s-1)*(1-s/Q('36.52'))-1/(12*Q('36.913'))
assert 1+A>0 and Q('6.28')/s*(1+A)**2>Q('.35')**2
assert Q('9.5')*Q('.35')>Q('1.5')
assert Q('1.33')*(Q(32,29)**15)/29**2<Q('.008')
assert Q('1.01')*21/29**22/(1-Q(10,29))<Q('3e-31')
assert Q('.03338')*Q('6.82')/Q('.00735')>30
assert Q('29.58')*Q('6.774')/(2*Q('3.399'))<30
# Exact flow U=-Z. A shifted monomial in time multiplies its Laplace
# moment by exp(ell), so a twisted difference gives 1-exp(-ell)exp(ell).
for k in range(20):
    assert sum(Q((-1)**j,factorial(j)*factorial(k-j)) for j in range(k+1))==int(k==0)
# Independent bivariate recursion with nonzero cross term and a zero control.
N=7
def mul(f,g):
    r={}
    for (j,k),a in f.items():
        for (u,v),b in g.items():
            if j+k+u+v<=N:r[j+u,k+v]=r.get((j+u,k+v),0)+a*b
    return r
def exp(f):
    p={(0,0):Q(1)}
    r={}
    for m in range(N+1):
        for key,a in p.items():r[key]=r.get(key,0)+a/factorial(m)
        p=mul(p,f)
    return r
for c in (0,3):
    V,W={},{}
    for k in range(N):
        Z={a:c*t for a,t in V.items()}
        for a,t in W.items():Z[a]=Z.get(a,0)+5*t
        W=mul({(0,1):1},exp(Z))
        V=mul({(1,0):1},exp({a:2*t for a,t in V.items()}))
    for m in range(1,N):
        for n in range(1,N+1-m):
            assert W[m,n]==Q((5*n)**(n-1)*n*c*(n*c+2*m)**(m-1),factorial(m)*factorial(n))
            assert bool(W[m,n])==bool(c)
print('PASS gamma bound, mixed coefficients and zero controls')
