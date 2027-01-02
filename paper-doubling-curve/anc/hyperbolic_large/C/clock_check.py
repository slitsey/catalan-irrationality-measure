"""Derivative estimates for the normalized real clock constraint in the trial tables."""
import sys,time
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from nodal import grid
import nodal as nd
from pencil import mat,a,eye,require,err,mag,ctx
def weights(n=116):
    return [a(90),a(10)]+[a((i+1)**2) for i in range(n)]
def weightednorm(M,dom,rng):
    t=M.transpose().tolist()
    return max(sum(mag(u)*v for u,v in zip(r,rng))/d for r,d in zip(t,dom))
def diagnostic(ip):
    n=116
    t0=time.monotonic()
    nd.init(n,336)
    w=weights(n)
    y=[a(1)]*2+w[2:]
    b,U=nd.trialpt(ip,a(0))
    r,D=nd.steps(b,U,grid[ip][2:],True,False,False)
    inv=D.mid().inv().mid()
    print(ip,'weighted inverse',float(weightednorm(inv,y,w)),'defect',float(weightednorm(eye(n+2)-inv*D,w,w)),flush=True)
    for t in [-1,1]:
        b,U=nd.trialpt(ip,a(t))
        r,E=nd.steps(b,U,grid[ip][2:],True,False,False)
        print(ip,t,'motion',float(weightednorm(eye(n+2)-inv*E,w,w)),'elapsed',round(time.monotonic()-t0,3),flush=True)
if __name__=='__main__' and sys.argv[1].isdigit():
    for i in sys.argv[1:]:diagnostic(int(i))


import tube as tb
from pencil import pol,W,size,Z0
def large(ip,rad,n):
    q,c,w,b,_=tb.prep(ip,n,256,0)
    x=tb.x
    def expand(Z):
        require(Z.h.is_zero(),'input coefficients')
        return W(Z.p(x*rad))
    return expand(q),expand(c),[expand(h) for h in w],expand(b)
def dist(v,ratio):
    # Trial disk in [-1/2,1/2] Chebyshev ellipse.
    h=mag(v.p[0]);r=size(v.p.right_shift(1))+v.h
    l=(ratio+1/ratio)/4; b=(ratio-1/ratio)/4
    # Minimum supporting plane distance for all directions
    if 4*l*h<1:return (b*(1-4*h*h).sqrt()-r).lower()
    if 4*l*h>1:return (l-h-r).lower()
    return (l-a('.5')-r).lower()
def extension(ip,R,n,count,ratio,show=False):
    q,c,w,b=large(ip,a(R),n)
    ratio=a(ratio)
    N,l,r=grid[ip][2:]
    lam=tb.exp(b*(-1));zc=c-a('.5')
    T=tb.log(q)*2
    D=[f*(i+1) for i,f in enumerate(w[1:])]
    def gj(z):
        p=tb.evala(w,z);h=tb.exp(T*p)
        return h,T*h*tb.evala(D,z)
    gc,dg=gj(zc)
    e0=gc-c;e1=dg+lam
    def J(z):
        y,d=gj(z)
        return y-e0-(z-zc)*e1-a('.5'),d-e1
    ms=dist(zc,ratio);ts=a(0);pk=a(0);maxr=a(0)
    start=time.monotonic()
    orbit=[tb.const(a('-.5'))]
    for i in range(2*(N+r)):
        xj=orbit[-1];ms=ms.min(dist(xj,ratio))
        y,d=J(xj)
        ts=1+d.n*ts;pk=pk.max(ts);maxr=maxr.max(y.n)
        orbit.append(y)
    A=b*(-2)
    # Net bound on the cardinal sum for |w|<=.8 and complex parameters
    def v(i):return tb.const(Z0) if i==0 else tb.exprel(A*i)*i
    V=[v(i) for i in range(-l,r+1)]
    h=(a('.8')*A.n).expm1()/A.n
    total=Z0
    for i in range(len(V)):
        t=a(1)
        for j in range(len(V)):
            if i!=j:t*=(h+V[j].n)*tb.inv(V[i]-V[j]).n
        total+=t
    for j in (range(116) if count==116 else [0,58,115]):
        p=(a(2*j+1)*a.pi()/(2*116)).cos()/2
        z=q*(p+a('.5'))-a('.5')
        ts=a(1)
        for k in range(2*N):
            ms=ms.min(dist(z,ratio))
            z,d=J(z)
            ts=1+d.n*ts;pk=pk.max(ts);maxr=maxr.max(z.n)
    if show:print('panel',ip,'R',R,'min',float(ms),'gain',float(pk),'radius',float(maxr),'card',float(total),'T',float(T.n),'composed w',float(tb.evala(w,tb.const(a('.50'))).n),'whole',float(sum(pi.n*a('.5')**i for i,pi in enumerate(w))),'time',round(time.monotonic()-start,2),flush=True)
    if count==116:
        require(ms>0 and pk<10**6 and maxr<a('.51') and total<10**10,'extension')
        require(T.n<7 and lam.n<2 and zc.n<a('.2') and q.p[0]-size(q.p.right_shift(1))-q.h>a('.02'),'scalar')
        require(sum(pi.n*a('.51')**i for i,pi in enumerate(w))<a('.5'),'value')
        require(sum(pi.n*a('.51')**i for i,pi in enumerate(D))<1,'slope')

        require(sum(pi.n*i*a('.51')**(i-1) for i,pi in enumerate(D) if i)<3,'second')
    return ms,pk,maxr,total
if __name__=='__main__' and sys.argv[1]=='extension':
    for i in map(int,sys.argv[5:]):
        try:extension(i,sys.argv[2],int(sys.argv[3]),3,sys.argv[4],True)
        except ValueError as ex:print('failure',i,ex,flush=True)




def extent_record(ip):
    ans=tb.receipt(ip)
    import hashlib
    ans['extension']=dict(radius='2.5',ellipse='1.25',size=40,precision=256,
        source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    return ans
def extended_path(ip):
    return Path(__file__).resolve().parent/('extent-%d.json'%ip)
if __name__=='__main__' and sys.argv[1]=='cover':
    import json
    if sys.argv[2]=='audit':
        for ip in range(9):require(json.loads(extended_path(ip).read_text())==extent_record(ip))
        print('EXTENSION AUDIT PASS',9*116)
    else:
        for ip in map(int,sys.argv[2:]):
            ready=extent_record(ip)
            extension(ip,'2.5',40,116,'1.25',True)
            require(ready==extent_record(ip))
            dst=extended_path(ip)
            tmp=dst.with_suffix('.tmp')
            tmp.write_text(json.dumps(ready,sort_keys=True),encoding='ascii')
            tmp.replace(dst)
            print('EXTENSION PASS',ip,flush=True)


