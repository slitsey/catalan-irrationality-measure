"""The eigenproblem in the split chart. Predictor generation and ball residuals."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from refinetip import *
def corr(a,X,Z):
    v,d,h,p,k,b,t,rho=X
    u=inputs(a,X)[3]
    return [d*Z[0],2*a*a*h*comp(v,u[1])*Z[2]]
def spectral(a,X,Z,step='1e-29',known=None):
    # Difference approximation to the directional term. Its analytic
    # second-order error is bounded separately in the paper (proof of Proposition B.7).
    s=X[-2]/X[-1];delta=B(step)
    U=Z[:-1].copy();U[-2]=s*Z[-2]
    f=system(a,X) if known is None else known
    W=system(a*(1+delta*Z[-3]),[x+delta*y for x,y in zip(X,U)])
    F=[(y-x)/delta for x,y in zip(f,W)]
    C=corr(a,X,Z)
    for j in [0,1]:F[j]+=(Z[-1]-1)*C[j]
    return F+[Z[-3]-1]
def vector(X,a,m):
    import local as loc
    g=loc.parameters(0,None)
    x=np.array(list(map(complex,flat(X,m))))
    A,Bm=loc.eq(complex(a),x,g,True)
    ee=1.98262345+1.08695025j
    z=np.zeros(len(A),complex);z[-2]=1
    for j in range(5):
        H=np.vstack([np.column_stack([A+ee*Bm,Bm@z]),np.eye(1,len(A)+1,len(A)-2)])
        if j==0:
            w=A+ee*Bm
            z=np.linalg.solve(np.vstack([w[:-1],np.eye(1,len(A),len(A)-2)]),np.r_[np.zeros(len(A)-1),1])
        else:
            d=np.linalg.solve(H,np.r_[(A+ee*Bm)@z,z[-2]-1]);z-=d[:-1];ee-=d[-1]
    return z,ee
def make0(X,Z,n,m):
    import local as loc
    g=loc.parameters(0,None);a=bt.a0;l=m+35
    Y=np.array(list(map(complex,flat(X,l))))
    z=np.array(list(map(complex,flat(Z[:-1],l))));ee=complex(Z[-1])
    A,Bm=loc.eq(complex(a),Y,g,True)
    J=np.vstack([np.column_stack([A+ee*Bm,Bm@z]),np.eye(1,len(A)+1,len(A)-2)])
    select=np.r_[np.arange(5)[:,None]*l+np.arange(m)[None,:]].ravel()
    select=np.r_[select,5*l+np.arange(4)]
    A0=np.linalg.inv(J[np.ix_(select,select)])
    low=J[:,select]@A0
    tail=np.vstack([low[i*l+m:(i+1)*l] for i in range(5)])
    D,E,H,I,K,L,W,S=[coeff(f,n) for f in mult(a,X)]
    Di,Hi,Ki,Li=[inv(u) for u in [D*ee,H*ee,K,L]]
    def conv(f,g):return np.convolve(f,g)[:len(g)]
    print('approximate inverse bounds',np.linalg.norm(A0,1),np.linalg.norm(tail,1),flush=True)
    def apply(v):
        yy=v[:5*n].reshape(5,n)
        low0=np.r_[yy[:,:m].ravel(),v[5*n:]]
        w=A0@low0
        rem=yy[:,m:].copy()
        rem[:,:l-m]-=(tail@low0).reshape(5,-1)
        f1,f2,f3,f4,f5=rem
        dd=conv(Ki,f3);dp=conv(Li,f4)
        dv=conv(Di,f1-conv(E,dd));dh=conv(Hi,f2-conv(I,dp))
        dk=(f5-conv(W,dh))/S[0]
        return np.r_[np.c_[w[:5*m].reshape(5,m),np.array([dv,dd,dh,dp,dk])].ravel(),w[5*m:]]
    return apply
def gen(n,m,N):
    import local as loc
    ctx.prec=352;settings();ctx.cap=n
    rows=read('tip-series.txt')
    def shape(z):
        U=unpack([P(list(row))(z) for row in zip(*rows)],680)
        return U
    X=shape(0);a=bt.a0
    z,ee=vector(X,a,m)
    print('init',ee,sum(abs(z)),flush=True)
    Z=unpack(list(map(A,loc.grow(z,n)))+[A(ee)],n)
    inv0=make0(X,Z,n,m)
    def solve(a,X,Z):
        f=system(a,X)
        for j in range(10):
            F=spectral(a,X,Z,known=f);err=magn(F)
            print('iteration',j,err.str(8),flush=True)
            if err<B('1e-22'):return Z
            y=inv0(np.array(list(map(complex,flat(F,n)))))
            Z=unpack([(v-A(complex(u))).mid() for v,u in zip(flat(Z,n),y)],n)
        raise ArithmeticError(err)
    base=solve(a,X,Z);dump('base-spec.txt',[flat(base,n)])
    vals=[]
    for i in range(N):
        z=A(2*B(i)/N).exp_pi_i()
        Y=solve(a+B('1e-11')*z,shape(z),base)
        vals.append(flat(Y,n))
    co=[[u/N for u in A.dft(list(v))] for v in zip(*vals)]
    dump('spec-series.txt',zip(*co))
if __name__=='__main__':gen(*map(int,sys.argv[1:]))
