"""Finite derivative and inverse checks. The candidate inverses are untrusted."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import *
from chart import cut,np
def major(col):
    return sum(abs(z) for z in col).upper()
def fsum(z,n):return sum(abs(z[j]) for j in range(n,z.length())).upper() if z.length()>n else B(0)
def cols(c,a,Z,n,h,m):
    g,H,v,d,t,o,rho,u,inner,hd,b,V,_=c
    Jp=b[3]*b[1]*hd[1]*rho**2/S
    Lp=b[2]*hd[2]*rho/S
    z=t if m>=0 else A(1)
    reJ=2*z*Jp*v
    reL=(m+2 if m>=0 else 1)*t*v*Lp
    reY=b[0]*hd[0]*u[0]
    zero=T([0]); one=T([1])
    def row(U,Y,W,q=0,r=0):
        if m<0:
            v1=U[0];v2=W[0]
            U=-U/a;W=W/(a*a)
            vals=[v1]+cut(U,n)[1:]+cut(Y,h)[2:]+[v2]+cut(W,n)[1:]+[q]
        else:vals=cut(U,n)+cut(Y,h)[2:]+cut(W,n)+[q,r]
        return vals,fsum(U,n)+fsum(Y,h)+fsum(W,n)
    k,j,y,e=unpack(Z,40,32,True)
    e1=e if m>=0 else a
    p=[one]*8
    for i in range(n):
        r=i*alpha**(i-1)*2*rho/R
        K=ch.power(ctx.cap,i)
        yield row(z*(p[6]+b[3]*p[4])+reJ*r-e1*K,-p[3]-reY*r,p[5]+p[7]+reL*r,alpha**i,(-C/R)**i)
        for l in [3,4,5,6,7]:p[l]=p[l]*u[l]
    for i in range(1,h):
        for l in range(3):p[l]=p[l]*u[l]
        if i>=2:yield row(z*b[3]*b[1]*p[1],ch.power(ctx.cap,i)-b[0]*p[0],b[2]*p[2])
    for i in range(n):
        v1=a if i and m<0 else A(1)
        j=ch.power(ctx.cap,i,v1)
        yield row(Jp*j,zero,Lp*j*(t if m<0 else 1))
    if m<0:yield row(zero,zero,Lp*v*a)
    else:
        yield row(-k,zero,zero)
        yield row(-V,zero,zero)
def up(x):
    bound=float(B(x).upper())*1.0000001+1.e-35
    assert B(x)<B(bound)
    return bound
def test(n,h,m,N,cap,upto=None):
    ctx.prec=95
    ctx.cap=cap
    data,r,b=load(m)
    out=[];overall=np.zeros(12)
    start=time.time()
    for i,X in enumerate(samples(data,N,1)):
        z=A(-2*B(i)/N).exp_pi_i();a=-r*z/(1+b*(1-z))
        X=list(X);c=chart(X,a,40,32)
        g,H,v,d,t,o,rho,u,inner,hd,b0,V,_=c
        P0=b0[3]*b0[1]*hd[1]*rho**2/S
        L0=b0[2]*hd[2]*rho/S
        row=[];metrics=[]
        for mode in (-1,m):
            li=list(cols(c,a,X[111:],n,h,mode))
            D=M([x[0] for x in li])
            U=np.array([[complex(z) for z in v[0]] for v in li])
            W=np.linalg.inv(U)
            if i==0 or 2*i==N:W=W.real.astype(complex)
            # Interpret all binary64 entries exactly. No BLAS result is trusted.
            A0=M(W.tolist())
            defect=D*A0
            for l in range(len(li)):defect[l,l]-=1
            err=max(up(major(c0)) for c0 in defect.tolist())
            normA=max(up(major(c0)) for c0 in A0.tolist())
            normD=max(up(major(c0)) for c0,y0 in li)
            tail=max(up(t0) for x0,t0 in li)
            metrics.extend([err,normA,normD,tail])
            row.append(W)
        metrics.extend([up(sm(P0)),up(sm(L0-L0[0])/abs(L0[0])),up(1/abs(L0[0])),up(1/abs(X[-2]))])
        assert all(x<y for x,y in zip(metrics,[1e-9,20,16,3,1e-9,16,16,3,2.5,.58,1.8,3.25])),metrics
        overall=np.maximum(metrics,overall)
        out.append(row)
        if i%16==0:print('mode',m,'node',i,round(time.time()-start,2),pretty(overall),flush=True)
        if upto is not None and i>=upto:return
    print('maxima',m,pretty(overall),flush=True)
    for j in [0,1]:
        a0=np.array([p[j] for p in out])
        worst=B(0);block=(155,205)[j]
        for i in range(a0.shape[1]):
            err=B(0)
            for l in range(a0.shape[2]):
                x=a0[:,i,l]
                v=A.dft(np.r_[x,np.conj(x[-2:0:-1])].tolist(),inverse=True)
                err+=major(v[block+1:])
            worst=maxv(worst,err)
        print('discard',j,block,worst,flush=True)
        assert worst<B('.0001')
if __name__=='__main__':test(*map(int,sys.argv[1:]))
