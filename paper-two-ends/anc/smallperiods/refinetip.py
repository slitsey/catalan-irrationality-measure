"""Projection predictor near the putative period-two fold. Only the checked output matters."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import balltip as bt
from balltip import *
from probe import inv
def coeff(f,n):return np.array([complex(f[j]) for j in range(n)])
def mult(a,X):
    C,r,c,R=bt.C,bt.r,bt.c,bt.R
    v,d,h,p,k,b,t,rho=X
    w,y,Pp,u,m1,m2,bo=inputs(a,X)
    q=a*a
    return [d,v-q*comp(diff(v),u[0])*(w-1)/r,2*q*h*comp(v,u[1]),1+q*h*h*comp(diff(v),u[1])/r,
            -comp(diff(k),u[2])/R,-comp(diff(k),u[3])/R,comp(diff(k),u[6])/R,T([-rho])]
def make(X,n,m):
    import local as loc
    g=loc.parameters(0,None);a=bt.a0
    M=[coeff(f,n) for f in mult(a,X)]
    # Section of the lifted block and the outgoing finite columns.
    l=m+36
    Y=np.array(list(map(complex,flat(X,l))))
    J=loc.eq(complex(a),Y,g)[1]
    select=np.r_[np.arange(5)[:,None]*l+np.arange(m)[None,:]].ravel()
    select=np.r_[select,5*l+np.arange(3)]
    A0=np.linalg.inv(J[np.ix_(select,select)])
    low=J[:,select]@A0
    tail=np.vstack([low[i*l+m:(i+1)*l] for i in range(5)])
    D,E,H,I,K,L,W,S=M
    Di,Hi,Ki,Li=[inv(u) for u in [D,H,K,L]]
    def conv(f,g):return np.convolve(f,g)[:len(g)]
    print('approximate inverse bounds',np.linalg.norm(A0,1),np.linalg.norm(tail,1),[sum(abs(y)) for y in [Di,E,Hi,I,Ki,Li,W,S]],flush=True)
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
def solve1(a,X,inv0,n,want='1e-37'):
    for j in range(16):
        F=system(a,X);err=magn(F)
        print('iteration',j,'residual',err.str(7),flush=True)
        if err<B(want):return X
        y=inv0(np.array(list(map(complex,flat(F,n)))))
        X=unpack([(v-A(complex(u))).mid() for v,u in zip(flat(X,n),y)],n)
    raise ArithmeticError(err)
def dump(name,rows):
    with open(name,'w',encoding='utf8') as f:
        for row in rows:
            f.write(' '.join(z.real.str(52,radius=False)+','+z.imag.str(52,radius=False) for z in row)+'\n')
def read(name):
    return [[bt.cpl(*v.split(',')) for v in row.split()] for row in Path(name).read_text().splitlines()]
def run(n,m,N):
    ctx.prec=205;ctx.cap=n;settings()
    X=initial(n,m)
    inv0=make(X,n,m)
    base=solve1(bt.a0,X,inv0,n)
    dump('base-tip.txt',[flat(base,n)])
    if not N:return
    rows=[]
    for j in range(N):
        z=A(B(2)*j/N).exp_pi_i()
        print('node',j,flush=True)
        sol=solve1(bt.a0+B('1e-11')*z,base,inv0,n)
        rows.append(flat(sol,n))
    co=[[u/N for u in A.dft(vals)] for vals in zip(*rows)]
    dump('tip-series.txt',zip(*co))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
