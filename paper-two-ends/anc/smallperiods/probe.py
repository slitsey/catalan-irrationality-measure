"""Repeller gauge, floating point investigation of the spatial disks."""
import numpy as np
from numpy.polynomial.polynomial import polyval as val,polyder as der
from math import pi
import sys
def basis(z,n):
    p=np.zeros((len(z),n),z.dtype)
    p[0,0]=1
    for i in range(1,n):p[:,i]=np.convolve(p[:,i-1],z)[:len(z)]
    return p
def scale(x,a):
    return x*a**np.arange(len(x))
def vec(n,i=0,val=1.):
    a=np.zeros(n,complex);a[i]=val;return a
def mul(x,y):
    return np.convolve(x,y)[:len(x)]
def shift(x,c,n):
    y=np.zeros(n,complex)
    for a in x[::-1]:
        y[1:]=y[1:]*c+y[:-1];y[0]=y[0]*c+a
    return y
def comp(f,x):
    return basis(x,len(f))@f
def inv(x):
    y=np.zeros_like(x)
    y[0]=1/x[0]
    for i in range(1,len(y)):y[i]=-y[:i]@x[i:0:-1]/x[0]
    return y
def residual(a,X,n,h,details=False):
    g=X[:n];H=np.r_[-1.,1.,X[n:n+h-2]]
    t=X[-1];w=X[-2];o=-2*der(g).sum()
    u=scale(H,1/o)
    Y=comp(g,mul(u,u))
    # Use two lifts for J, one for L
    def lift(p):return comp(g,mul(p,p))
    def lift_series(s,k):
        x=shift(H,s/o**k,n)
        x=scale(x,1/o**k)
        for j in range(k):x=lift(x)
        return x
    J=lift_series(w,2)
    L=lift_series(t*w,1)
    D=np.zeros(n,complex)
    d=scale(g,a*a); d[0]=0
    for i in range(int(np.ceil(np.log2(n)))+1):
        M=basis(D,n)
        b=M@L+d
        b[0]=0
        D-=mul(b,inv(M[:,:-1]@der(L)))
    U=D/t
    out=comp(J,U)/a
    if details:
        v=U+vec(n,0,w)
        l=comp(H,v*t/o);j=comp(H,v/o**2);p=lift(j)
        return {'g':g,'H':H,'v':v,'Larg':v*t/o,'Jarg':v/o**2,'l2':mul(l,l),'j2':mul(j,j),'p2':mul(p,p),'o':o,'t':t,'w':w,'D':D}
    return np.r_[g[0]+L[0],g.sum()+1,g[2:]-out[2:],H[2:]-Y[2:],J[0]-a*g[0],t*L[1]+a*J[1]]
def start(n,h):
    H=np.array([-1.,1.])
    for i in range(2,h):H=np.r_[H,-2*H[-1]/(2*i*(2*i-1))]
    return np.r_[1.,-2.,np.zeros(n-2),H[2:],pi*pi/8,0.].astype(complex)
def solve(a,X,n,h):
    def F(x):return residual(a,x,n,h)
    for i in range(10):
        r=F(X)
        if max(abs(r))<3e-13: return X
        J=np.array([((F(X+v)-F(X-v))/(2e-6)) for v in np.eye(len(X))*1e-6]).T
        X=X-np.linalg.solve(J,r)
    raise ValueError(max(abs(r)))
def trace(n,h,r,b,count):
    X=start(n,h)
    for u in np.linspace(.02,r,12):
        X[-1]*=u/old if u!=.02 else 0
        if not X[-1]:X[-1]=.02*2/pi
        old=u
        X=solve(-u,X,n,h)
    for i in range(count+1):
        z=np.exp(1j*pi*i/count)
        a=-r*z/(1+b*(1-z))
        X=solve(a,X,n,h)
        d=residual(a,X,n,h,True)
        if i in [0,1,count//2,count]:
            print('at',i,'a',a,'t',d['t'],'omega',d['o'],'s',d['o']*d['t'])
            print('g,H,v scaled coeffs')
            for k,R in [('g',1.65),('H',.5),('v',1.65)]:
                print(k,np.abs(scale(d[k],R))[:20].round(10))
            for R in [1.3,1.5,1.7,1.9,2.1]:
                print(R,*[round(sum(abs(scale(d[k],R))),6) for k in ['Larg','Jarg','l2','j2','p2']],flush=True)
if __name__=='__main__':
    trace(int(sys.argv[1]),int(sys.argv[2]),.4117,.3,16)
