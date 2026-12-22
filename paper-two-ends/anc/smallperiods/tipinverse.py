"""Finite inverse and outgoing product in the split chart, using ball entries."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from refinetip import *
def colgen(a,X,m):
    C,r,c,R=bt.C,bt.r,bt.c,bt.R
    v,d,h,p,k,b,t,rho=X
    q=a*a
    w,y,Pp,u,m1,m2,bo=inputs(a,X)
    D,E,H,I,K,L,W,S=mult(a,X)
    z=T([0]);one=T([1]);zz=A(0);power=one
    V=one;Y=one
    for j in range(m):
        yield [D*power-q*V,q*h*h*Y,z,z,z,zz,zz,zz]
        V*=u[0];Y*=u[1];power=power*T([0,1])
    for i,block in enumerate([[E,z,K,z,z],[z,H,z,z,W],[z,I,z,L,z]]):
        for j in range(m):
            yield [T([0]*j+f.coeffs()) for f in block]+[bo**j if i==1 else zz,zz,zz]
    x2=x3=x4=x5=x6=one;d2=d4=z
    for j in range(m):
        yield [z,z,-(d*d2+a*t*d4)/R,x3-t*x5,x6+T([0]*j+[-rho]),zz,j*bo**(j-1)/R if j else zz,m1**j-t*m2**j]
        d2=u[2]*d2+m1**j;d4=u[4]*d4+m2**j
        x3*=u[3];x5*=u[5];x6*=u[6]
    yield [z,z,z,z,z,ev(diff(h),bo)/R-1,ev(diff(diff(k)),bo)/R**2,zz]
    yield [z,z,-a*comp(Qdiv(k,m2),u[4])/R,-comp(k,u[5]),z,zz,zz,-ev(k,m2)]
    yield [z,z,z,z,-k,zz,zz,zz]
def bounds(a,X,m):
    C,r,c,R=bt.C,bt.r,bt.c,bt.R
    v,d,h,p,k,b,t,rho=X
    w,y,Pp,u,m1,m2,bo=inputs(a,X)
    B0=B('1.06')
    print('mass inputs unit',*[sm(f).str(8) for f in u],flush=True)
    print('mass inputs 1.06',*[sm(f,B0).str(8) for f in u],flush=True)
    print('mass profile 1.06',*[sm(f,B0).str(8) for f in X[:5]],flush=True)
    print('unit derivatives',*[sm(diff(f)).str(8) for f in X[:5]],flush=True)
    print('unit mass',*[sm(f).str(8) for f in X[:5]],*[abs(t0).str(8) for t0 in X[5:]],flush=True)
    mm=mult(a,X)
    print('multipliers, trunc',*[sm(f).str(8) for f in mm],flush=True)
    print('multipliers 1.06, trunc',*[sm(f,B0).str(8) for f in mm],flush=True)
    for j in [0,2,4,5]:
        p=mm[j];cand=T([v.mid() for v in (1/p).coeffs()])
        print('recip',j,sm(cand).str(8),sm(1-cand*p).str(8),sm(cand,B0).str(8),flush=True)
def invert(m,n):
    ctx.prec=106;ctx.cap=680;settings()
    t0=time.time();a=bt.a0
    X=unpack(read('base-tip.txt')[0],680)
    bounds(a,X,m)
    assert n<680 and m<n
    A0=[];tails=[]
    for i,Y in enumerate(colgen(a,X,m)):
        A0.append(flat(Y,m))
        tails.append([f[j] for f in Y[:5] for j in range(m,n)])
    print('columns',len(A0),round(time.time()-t0,2),flush=True)
    D=M(A0)
    W=np.linalg.inv(np.array([list(map(complex,row)) for row in A0]))
    del A0
    U=M(W.tolist())
    def norm(D):
        return max(sum(abs(u) for u in row).upper() for row in D.tolist())
    print('candidate norm',norm(U),flush=True)
    prod=D*U
    for i in range(len(W)):prod[i,i]-=1
    print('product defect',norm(prod),round(time.time()-t0,2),flush=True)
    del D,prod
    V=M(tails);del tails
    print('outgoing',norm(U*V),round(time.time()-t0,2),flush=True)
if __name__=='__main__':invert(*map(int,sys.argv[1:]))
