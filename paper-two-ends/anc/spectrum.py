"""Trial collocation and integer residual of the real eigenfunction and its jets."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from match import *
from flint import arb as R, arb_mat as Mat, ctx, arb_poly as RP
ctx.prec=700
dat=load()
m=80
def real(a):return (R(a)/D).mid()
def toint(t):return (t.mid()*D).floor().unique_fmpz()
def poly(f):return RP(list(map(real,f.coeffs())))
Q,G,_,_,_,_=mapjet(dat,1)
q=real(Q[0]);g=poly(G[0]);gp=g.derivative()
nodes=[(((2*j+1)*R.pi()/(2*(m+1))).cos()/2).mid() for j in range(m+1)]
def powers(z):
    l=[R(1)]
    for i in range(m):l.append((z*l[-1]).mid())
    return l
def lift(a):return [R(f).mid() for f in a]
def solve(A,y):
    v=A.solve(Mat(len(y),1,lift(y)),algorithm='approx',nonstop=True)
    return [v[j,0].mid() for j in range(len(y))]
X=[powers(z) for z in nodes]
C=powers(-R(1)/2)
T=[lift([a/q+b/gp(z) for a,b in zip(powers(q*(z+R('.5'))-R('.5')),powers(g(z)-R('.5')))]) for z in nodes]
L=R('29.5763');v=[R(1)]+[R(0)]*m
for j in range(8):
    cols=[lift([L*a-b for a,b in zip(x,t)]) for x,t in zip(X,T)]
    a=[sum(b*y for b,y in zip(x,v)).mid() for x in X]
    F=Mat([[b]+r for r,b in zip(cols,a)]+[[0]+C])
    dl,*dv=solve(F,[-sum(b*y for b,y in zip(x,v)) for x in cols]+[1-sum(b*y for b,y in zip(C,v))])
    L=(L+dl).mid();v=lift([x+y for x,y in zip(v,dv)])
log('base',float(L))
def normalize(lam,w,k):
    y=ZP(list(map(toint,w)))
    return toint(lam),y+(D if not k else 0)-evaluate(y,-D//2)
base=normalize(L,v,0)
def add(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def timesjet(a,b):
    x,y,z,w=a;p,q1,r,s=b
    return [x*p,x*q1+y*p,x*r+z*p,x*s+y*r+z*q1+w*p]
def divjet(a,k):return [x//k for x in a]
def muljet(a,b):return divjet(timesjet(a,b),D)
def comp(v,x):
    # Fixed denominators and untruncated spatial products.
    a=[zero]*4
    for j in range(m,-1,-1):
        a=add(muljet(a,x),[p[j] for p in v])
    return a
def moment(t,k):
    if k:t=t.derivative()
    if k>1:t=t.derivative()
    if k>2:t=t.derivative()
    return sum(abs(x)>>(j) for j,x in enumerate(t.coeffs()))
def residual(i,Zs):
    Q,G,_,_,_,_=mapjet(dat,i)
    l,V=map(list,zip(*Zs))
    # q G' (L v - v(qx)/q - v(G)/G')
    qx=[times(xx,x) for x in Q];qx[0]-=D//2
    g=list(G);g[0]-=D//2
    dp=[p.derivative() for p in G]
    return sub(muljet(dp,sub(muljet(Q,muljet(l,V)),comp(V,qx))),muljet(Q,comp(V,g)))
def solve_for(p):
    a=poly(p)
    dy=solve(F,[(-a(z)/(q*gp(z))).mid() for z in nodes]+[0])
    return normalize(dy[0],dy[1:],1)
def trig(p):
    # x - 1/2 = (z + z^-1)/4; z on the unit circle.
    # Exact Laurent coefficients for the low portion. Absolute monomial tail.
    out=[]
    k=550
    for j in range(4):
        a=p.coeffs()
        c=[Z(0)]*(2*k+1)
        for n0,t in enumerate(a[:k+1]):
            a0=t<<(2*(k-n0))
            for l in range(n0+1):
                c[k+2*l-n0]+=a0*comb(n0,l)
        out.append((sum(map(abs,c))>>(2*k))+2+sum((abs(x)>>s)+1 for s,x in enumerate(a[k+1:],k+1)))
        p=p.derivative()
    return out
def test(i):
    blank=Z(0),zero
    zz=[base]+[blank]*3
    H=residual(i,zz)
    zz[1]=solve_for(H[1]);zz[2]=solve_for(H[2])
    zz[3]=solve_for(residual(i,zz)[3])
    H=residual(i,zz)
    for j,(lam,y) in enumerate(zz):
        log('slot',i,j,'delta',fl(lam),'v',[fl(moment(y,k)) for k in range(4)],'l1',size(y),'H',[fl(moment(H[j],k)) for k in range(4)])
        residual_norms=trig(H[j])
        log('trig',[fl(x) for x in residual_norms])
        assert m==80
        assert norm(y)<10**17*D and abs(evaluate(y,-D//2)-(0 if j else D))<1000
        assert all(moment(y,k)<bound*D for k,bound in enumerate([[2,1,2,6],[2,7,30,200],[2,7,30,200],[20,50,400,4000]][j]))
        assert max(residual_norms[:[4,3,3,2][j]])*10**[28,28,28,29][j]<D
        mid=[29576303,-470390745,80770604 if i==1 else 12836770,-3760880304 if i==1 else -2549992118][j]
        assert abs(lam*10**6-mid*D)<2*D
    return zz
if __name__=='__main__':
    test(1);test(2)
    print('PASS both spectral jets')
