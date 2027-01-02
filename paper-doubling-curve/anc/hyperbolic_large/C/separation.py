"""Real bounds for the comparison of the true clock and the trial graphs."""
import sys,math
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import inverse as ic
from pencil import a,ctx,Z0,require,mag,pol,mat,size,err
from clock_grid import grid
def real_card(ip):
    lo,hi,N,l,r=grid[ip]
    ev=ew=a(0)
    for k in range(lo,hi):
        A=a(k)/500;B=a(k+1)/500
        def v(t,x):return (-t*x).expm1()/(-t) if not t.is_zero() else a(x)
        J=range(-l,r+1)
        R=-v(B,-a('.82'))
        D={i:v(A,i)-v(A,-a(N)-a('.5')) for i in J}
        rem=B.exp()*(1+1/D[0])*R/(1-R/D[0])
        for i in J:
            if i:rem*=(R+(v(A,i) if i>0 else -v(B,i)))/D[i]
        Y={i:(v(A,i)+a('.001') if i>0 else a('.501')-v(B,i)) for i in J}
        total=a(0)
        for i in J:
            t=a(1)
            for j in J:
                if j==i:continue
                u,h=sorted((i,j))
                step= (v(A,min(h,0))-v(A,min(u,0)))+(v(B,max(h,0))-v(B,max(u,0)))
                t*=Y[j]/step
            total+=t
        ev=ev.max(rem);ew=ew.max(total)
    return ev,ew
def budget(ip,R0,B0,show=True):
    lo,hi,N,l,r=grid[ip]
    s=(-a(lo)/500).exp();rho=s/(1-(1-s)/4)**2
    H=a('3.75')*sum(rho**j for j in range(N+r+1))
    rem,leb=real_card(ip)
    d=ic.divisor(ip)
    p2=(a(2)*sum(i**4 for i in range(1,117))).sqrt()
    arg=23*H
    w=H*(10*arg**2+53*arg+10**6)
    cum=(1+leb)*w+2164*arg+10000
    hess=(p2*cum/d+10**7)*B0
    # residual at true clock arguments including weighted DCT of the interpolation error
    tc=a('2.8');f=1/tc
    weight=2*(1+f)/(1-f)**3
    trial=R0
    ys=4*weight*rem+p2*(leb+1)*H*a('3e-47')/d+a('2e-45')
    y=(trial+ys)*B0
    if show:print(ip,*(float(t) for t in (H,leb,hess,trial,ys,y,4*hess*y)))
    return y,hess
if __name__=='__main__' and len(sys.argv)==1:
    ctx.prec=120
    for ip in range(9):budget(ip,a('1e-29'),a(500))



def tight_target(ip):
    return ['1e-34','1e-34','1e-34','1e-33','1e-33','1e-31','1e-31','1e-31','1e-31'][ip]
def upper_space(ip):
    # The same parameter norm and order as in the graph tests.
    tb=ic.cc.tb
    q,c,w,b,lam=tb.prep(ip,60,320,0)
    zc=c-a('.5')
    T=tb.log(q)*2
    g=lambda z:tb.exp(T*tb.evala(w,z))
    dg=g(zc)*T*tb.evala([f*(i+1) for i,f in enumerate(w[1:])],zc)
    e0=g(zc)-c;e1=dg+lam
    y=tb.const(a('-.5')); N=grid[ip][2]
    for k in range(2*N+2):
        if k==2*N:y0=y
        y=g(y)-e0-(y-zc)*e1-a('.5')
    den=y-y0
    bound=max(mag(den.p((a(2*k+1-64)+err(a(1)))/64)) for k in range(64))+den.h
    return (bound/ic.divisor(ip)).upper()
def reduced(ip):
    import json
    source=ic.cc.tb.receipt(ip)
    dst=Path(__file__).resolve().parent/('refined-%d.json'%ip)
    e0,e1,den,val=ic.cc.tb.verify(ip,60,320,116,0,0,False)
    rel=upper_space(ip)
    require(rel<a('3.9') and den>a('8e-6') and e0<a('1e-32') and e1<a('1e-32'))
    require(val<a(tight_target(ip)) and ic.cc.tb.receipt(ip)==source)
    out=dict(source=source,upper='3.9',node=tight_target(ip))
    tmp=dst.with_suffix('.tmp')
    tmp.write_text(json.dumps(out,sort_keys=True),encoding='ascii');tmp.replace(dst)
    print('REFINEMENT PASS',ip,float(val),float(rel),flush=True)
if __name__=='__main__' and sys.argv[1]=='tight':
    for ip in map(int,sys.argv[2:]):reduced(ip)



