"""Construct trial data only. No inference uses the accuracy of this solve."""
import os, sys, json
from pathlib import Path
here = Path(__file__).resolve().parent
anc = here
if os.environ.get('ANC_PYLIBS'): sys.path.insert(0, os.environ['ANC_PYLIBS'])
sys.path.insert(0, str(here))
import stokes as st
from stokes import (Z, ZP, D, M, K, n, h, one, xx, zero, mul, scalar, fl, rd, val,
                    mp, log, evaluate, compose, norm, size, prep)
os.chdir(anc)
X=st.read()
q,c,s,k,g,g0,_,_=prep(X)
L=-k//2
e1,e2=st.complex_exp(s)
e1-=one
def pack(X):
    return [int(X[0]),int(X[1])]+list(map(int,X[2].coeffs()))
def save(d):
    (here/'jets.json').write_text(json.dumps({key:pack(x) for key,x in d.items()},indent=1)+'\n')
def solve(r0,r1,E):
    rhs=[r0,r1]+[E[i]*D//tau for i in range(M+1)]
    v=[sum(col[i]*a for col,a in zip(ib,rhs))//D for i in range(M+3)]
    z=ZP(v[2:])
    log('solve',fl(v[0]),fl(v[1]),size(z))
    return v[0],v[1],z
def affine():
    dp=g0.derivative()
    t=mul(xx,q)-D//2; u=-D//2
    r=zero;v=Z(0);sums=[]
    for i in range(2*(n+h)):
        if i<2*n:
            r=mul(compose(dp,t),r)+t-(c-D//2)
            t=compose(g0,t)-D//2
        v=scalar(evaluate(dp,u),v)+u-(c-D//2)
        u=evaluate(g0,u)-D//2
        if (i+1)%2==0 and i+1>=2*(n-h):sums.append(v)
    return sum((mul(f,a) for f,a in zip(st.lagrange(s),sums)),zero)-r
cols,_,p1,tau=st.system(X)
ib=st.inverse_columns(cols)
a=affine()
data={'base':X,'u':solve(0,L,-mul(a,L)),'r':solve(0,0,mul(p1,e1)),'i':solve(0,0,mul(p1,e2))}
import match
match.cut=88  # Candidate generation only. The independent check uses degree 132.
for key,i in [('uu',0),('ur',1),('ui',2)]:
    z=match.rows(data,i,second=False)
    data[key]=solve(*(-v for v in z))
if '--check' in sys.argv:
    if data!=match.load():
        raise ValueError('Regenerated trial differs from jets.json')
    log('PASS regenerated trial agrees with jets.json')
else:
    save(data)
log('trial complete')
