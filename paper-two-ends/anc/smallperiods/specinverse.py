"""Ball inverse for the normalized fixed-s spectral system at the putative fold."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tipinverse import *
from tipspec import corr
def specgen(a,X,Z,m):
    C,r,c,R=bt.C,bt.r,bt.c,bt.R
    v,d,h,p,k,b,t,rho=X
    q=a*a;e=Z[-1]
    w,y,Pp,u,m1,m2,bo=inputs(a,X)
    H=2*q*h*comp(v,u[1])
    G=colgen(a,X,m)
    for j in range(5*m+1):
        Y=next(G)
        if j<m:Y[0]+=(e-1)*d*T([0]*j+[1])
        if 2*m<=j<3*m:Y[1]+=(e-1)*H*T([0]*(j-2*m)+[1])
        yield Y+[A(0)]
    df=Qdiv(k,m2)
    # derivative with respect to u (log input scale). Differentiate K(aw)
    # before dividing at w=1, using the polynomial divided difference of K'.
    kp=diff(k)
    U=-t*a/R*(comp(kp,u[4])+a/R*comp(Qdiv(kp,m2),u[4]))
    yield [-2*q*comp(v,u[0]),2*q*h*h*comp(v,u[1]),U,-t*a*y/R*comp(kp,u[5]),T([0]),A(0),A(0),-t*a/R*ev(kp,m2),A(1)]
    dt=next(G);dr=next(G)
    yield [x+(t/rho)*y0 for x,y0 in zip(dr,dt)]+[A(0)]
    yield corr(a,X,Z)+[T([0]) for i in range(3)]+[A(0)]*4
def check(m,n):
    ctx.prec=108;ctx.cap=681;settings()
    t0=time.time();a=bt.a0
    X=unpack(read('base-tip.txt')[0],680)
    Z=unpack(read('base-spec.txt')[0],420)
    print('norm Z',magn(Z),'e',Z[-1],'mass at 1.06',sum(sm(z,B('1.06')) for z in Z[:5]),flush=True)
    A0=[];tails=[]
    for i,Y in enumerate(specgen(a,X,Z,m)):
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
if __name__=='__main__':check(*map(int,sys.argv[1:]))
