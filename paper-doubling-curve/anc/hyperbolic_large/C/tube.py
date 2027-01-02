"""Bounds for the given polynomial trial in the parameter Taylor algebra."""
import os,sys,json,time
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import nodal as nd
import pencil as pc
from pencil import a,pol,ctx,mat,ser,W,err,Z0,mag,require,pt,size,normtail
from clock_grid import grid
x=pol([0,1]);one=pol([1])
def const(t):return W(pol([t]))
def log(P):
    w=P.p[0];Q=P.p-w;r=size(Q)/w
    require(w>0 and r+P.h/w<a('.91'),'logarithm')
    B=pol(ser(P.p.coeffs()).log().coeffs())
    # Bound the derivative residual for nonlinear as well as linear q.
    A=Q.derivative()*x-B.derivative()*x*P.p
    v=(normtail(A,K)/K+P.h)/(w-size(Q)-P.h)
    return W(B,v)
def inv(P):
    B=pol(ser(P.p.coeffs()).inv().coeffs())
    e=normtail(B*P.p,K)+P.h*size(B)
    require(e<1,'reciprocal')
    return W(B,e*size(B)/(1-e))
def exp(P):
    B=pol(ser(P.p.coeffs()).exp().coeffs())
    A=P.p.derivative()*x
    d=K-size(A)
    require(d>0,'exponential')
    tail=normtail(A*B,K)/d
    return W(B,tail+(size(B)+tail)*P.h.expm1())
def evala(coeff,t):
    g=coeff[-1]
    for h in reversed(coeff[:-1]):g=g*t+h
    return g
def exprel(t):
    # integral of exp(tx) for x between 0 and 1
    if not t.p[0].contains(0) and size(t.p.right_shift(1))+t.h < abs(t.p[0])*a('.95'):
        D=exp(t)-1
        P=pol((ser(D.p.coeffs())/ser(t.p.coeffs())).coeffs())
        low=mag(t.p[0])-2*t.p[0].rad()-size(t.p.right_shift(1))-t.h
        require(low>0,'exprel separation')
        return W(P,(D.h+normtail(P*t.p,K)+size(P)*t.h)/low)
    r=t.n
    require(r<1)
    # Taylor expansion in t with rigorous unrestricted intensity assigned to tail
    # remainder has support in high degrees only if t(0)=0, so use exact analytic division
    if t.p[0].is_zero():
        tmp=ctx.cap
        ctx.cap=K+1
        B=pol(ser(t.p.coeffs()).exp().coeffs())
        ctx.cap=tmp
        C=pol(B.right_shift(1).coeffs())
        require(t.h.is_zero() and t.p.degree()==1)
        return W(C*(1/t.p[1]),a(3)*r**K/a(__import__('math').factorial(K+1)))
    z=const(a(1))
    for j in range(64,0,-1):z=z*t*(a(1)/(j+1))+1
    return z.expand(a(3)*r**65/a(__import__('math').factorial(66)))
def prep(ip,n,prec,half=0):
    global K
    K=n;pc.conf(n,'1');ctx.prec=prec
    ns=nd.gettrial(ip)
    lo,hi,N,l,r=grid[ip]
    # normalize each parameter subinterval to [-1,1]
    t=x if not half else (x+half)*a('.5')
    b=W((t*(hi-lo)+(hi+lo))*(a(1)/2000));lam=exp(b*(-1))
    pk=[one,t]
    while len(pk)<ns.nrows():pk.append(2*t*pk[-1]-pk[-2])
    bc=mat([[u[i] for u in pk] for i in range(len(pk))])*ns
    Q,C=map(lambda z: W(pol(z)),bc.transpose().tolist()[:2])
    # spatial polynomials in z=x-.5
    w0=[one,2*x]
    while len(w0)<ns.ncols()-2:w0.append(4*x*w0[-1]-w0[-2])
    P=mat([[u[i] for u in w0] for i in range(len(w0))])
    coeff=[W(pol(f)) for f in (P*mat(bc.transpose().tolist()[2:])).tolist()]
    return Q,C,coeff,b,lam
def verify(ip,n=52,prec=288,m=116,which=0,half=0,disp=True):
    clock=time.monotonic()
    N,l,r=grid[ip][2:]
    q,c,w,b,lam=prep(ip,n,prec,half)
    zc=c-a('.5');T=log(q)*2
    d=[g*(i+1) for i,g in enumerate(w[1:])]
    g=lambda z:exp(T*evala(w,z))
    gc=g(zc);dg=gc*T*evala(d,zc)
    e0=gc-c;e1=dg+lam
    def J(z):return g(z)-e0-(z-zc)*e1-a('.5')
    if disp:print('scale',ip,half,float(e0.n),float(e1.n),'T',float(T.n),'c',float(zc.n))
    y=[const(a('-.5'))]
    for j in range(2*(N+r)):
        y.append(J(y[-1]))
    shift=y[2*N]
    den=y[2*N+2]-shift
    floor=min(den.p((a(2*k+1-16)+err(a(1)))/16).lower() for k in range(16))-den.h
    if disp:print('orbits',float(shift.h),float(den.h),float(floor),'time',time.monotonic()-clock)
    require(floor>0,'spacing')
    # all cardinal denominators as products of normalized differences
    A=b*(-2)
    def v(i):return const(Z0) if i==0 else exprel(A*i)*i
    V=[v(i) for i in range(-l,r+1)]
    sup=Z0
    indices=list(range(m)) if which==0 else [0,m//2,m-1]
    terms=[]
    for i in range(len(V)):
        u=y[2*(N-l+i)]-shift
        if i==l:continue
        for j in range(len(V)):
            if i!=j:u=u*inv(V[i]-V[j])
        terms.append((i,u))
    for j in indices:
        xn=(a(2*j+1)*a.pi()/(2*m)).cos()/2
        z=q*(xn+a('.5'))-a('.5')
        for _ in range(2*N):z=J(z)
        wj=evala(w,const(xn))
        h=wj*exprel(A*wj)
        # prefix and suffix cardinal products
        diff=[h-u for u in V]
        P=[const(a(1))]
        for t in diff:P.append(P[-1]*t)
        S=[const(a(1))]
        for t in reversed(diff):S.append(S[-1]*t)
        ev=shift
        for i,u in terms:ev=ev+P[i]*S[len(V)-1-i]*u
        er=(ev-z)
        if disp and which:print('node',j,float(er.h/floor),float(size(er.p)/floor),'zerr',float(z.h),'time',round(time.monotonic()-clock,2))
        sup=sup.max(er.n/floor)
    if disp:print('panel',ip,half,n,m,'max error',float(sup),'seconds',round(time.monotonic()-clock,2),flush=True)
    return e0.n,e1.n,floor,sup
if __name__=='__main__' and sys.argv[1]!='cover':
    ip,n,half=map(int,sys.argv[1:4])
    if ip<0:
        for j in range(1,9):
            try:verify(j,n,320,116,1,half)
            except ValueError as exc: print('fail',j,exc)
    else:verify(ip,n,320,116,1,half)






def digest(ip):
    import hashlib
    src=Path(__file__).resolve().parent
    return {f:hashlib.sha256((src/f).read_bytes()).hexdigest() for f in ['pencil.py','clock_grid.py','nodal.py','tube.py','clock-%d.json'%ip]}
def receipt(ip):return dict(panel=list(grid[ip]),inputs=digest(ip),n=60,nodes=116,bits=320,scale='1e-32',spacing='8e-6',point='1e-30')
def accept(ip):
    target=receipt(ip)
    e,d,f,q=verify(ip,60,320,116,0,0,False)
    require(e<a(target['scale']) and d<a(target['scale']) and f>a(target['spacing']) and q<a(target['point']),'trial tube')
    require(target==receipt(ip),'source changed')
    dst=Path(__file__).resolve().parent/('uniform-%d.json'%ip)
    fil=dst.with_suffix('.tmp')
    fil.write_text(json.dumps(target,sort_keys=True),encoding='ascii')
    fil.replace(dst)
    print('TUBE PASS',ip,116,float(e),float(d),float(f),float(q),flush=True)
def audit_tubes():
    lo=0
    for ip in range(len(grid)):
        file=Path(__file__).resolve().parent/('uniform-%d.json'%ip)
        require(json.loads(file.read_text())==receipt(ip))
        require(grid[ip][0]==lo)
        lo=grid[ip][1]
    require(lo==275)
    print('UNIFORM TRIAL AUDIT PASS',len(grid),116*len(grid),'from 0 to .275')
if __name__=='__main__' and sys.argv[1]=='cover':
    if sys.argv[2]=='audit':audit_tubes()
    else:
        for i in map(int,sys.argv[2:]):accept(i)

