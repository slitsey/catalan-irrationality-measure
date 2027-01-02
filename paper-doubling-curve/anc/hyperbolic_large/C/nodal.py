"""Finite clock system on the real Chebyshev nodes. No trial inverse is trusted."""
import os,sys,json,time
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from pencil import a,pol,ctx,mat,col,eye,err,mag,pt,ri,require
from clock_grid import grid
import numpy as np
paper=Path('C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/catalan-pub-witt/paper-two-ends')
zero,one=a(0),a(1)
def gridpoint(b):
    return next((N,l,r) for lo,hi,N,l,r in grid if lo-1e-9<=float(b)*1000<=hi+1e-9)
def norm1(X):
    return max(sum(mag(t) for t in row) for row in X.transpose().tolist())
def evec(X):
    return sum(mag(t) for t in X)
def init(n,prec=192):
    global K,pts,to_cheb,to_pow,x
    K=n;ctx.prec=prec;x=pol([0,1])
    pts=[((a(2*j+1)*a.pi()/(2*n)).cos()/2).mid() for j in range(n)]
    # z=x-.5, T_n(2z)
    polys=[pol([1]),x*2]
    while len(polys)<n:polys.append((x*4)*polys[-1]-polys[-2])
    to_pow=mat([[p[i] for p in polys] for i in range(n)])
    to_cheb=mat([[(a((2*j+1)*i)*a.pi()/(2*n)).cos()*a(2 if i else 1)/n for j in range(n)] for i in range(n)])
    pts=[(a(2*j+1)*a.pi()/(2*n)).cos()/2 for j in range(n)]
def seed():
    coeffs=[a(c)/2**384 for c in json.loads((paper/'anc/center.json').read_text())]
    q,c=coeffs[:2];w=pol(coeffs[2:])
    return [q.mid(),c.mid()]+[v.mid() for v in (to_cheb*col([w(y) for y in pts])).entries()]
def chebrow(z):
    h=[one,2*z]
    while len(h)<K:h.append(4*z*h[-1]-h[-2])
    return h
def poly_inc(p,deg):
    return [p[i] for i in range(deg)]
def steps(b,U,window,withmat=True,display=False,trypt=True):
    q,c,*cv=U
    w=pol((to_pow*col(cv)).entries())
    # real argument z = x-.5
    lam=(-b).exp();T=-2*q.log()
    N,l,r=window
    def G(z):return (-T*w(z)).exp()
    D=w.derivative()
    Z=c-a('.5');gc=G(Z);dg=-T*gc*D(Z)
    dd=T*gc*(T*D(Z)**2-D.derivative()(Z))
    def J(z):
        g=G(z);return g-(gc-c)-(dg+lam)*(z-Z)-a('.5'),-T*g*D(z)-(dg+lam),g
    def tx(v):return v if b.is_zero() else (-2*b*v).expm1()/(-2*b)
    vj=[tx(a(i)) for i in range(-l,r+1)]
    pp=pol([1])
    for t in vj:pp*=x-t
    # Multiplying all the other factors avoids a synthetic division at a large node.
    basis=[]
    for i,t in enumerate(vj):
        u=pol([1])
        for j,y in enumerate(vj):
            if i!=j:u*=x-y
        basis.append(u*(1/u(t)))
    # scalar orbit in z coordinates
    zs=[-a('.5')];ds=[];gs=[]
    for i in range(2*(N+r)):
        z,d,g=J(zs[-1])
        zs.append(z.mid() if trypt else z);ds.append(d);gs.append(g)
    L=sum((h*(zs[2*(N-l+i)]-zs[2*N]) for i,h in enumerate(basis)),pol([]))
    den=zs[2*N+2]-zs[2*N]
    cw=chebrow(Z)
    cd=[zero,a(2)]
    for i in range(2,K):cd.append(4*cw[i-1]+4*Z*cd[-1]-cd[-2])
    # derivative of raw G in q,c,profile directions, then of G'
    v=[2*gc*w(Z)/q,zero]+[-T*gc*u for u in cw]
    vd=[(2*gc/q)*D(Z)*(1-T*w(Z)),zero]+[-T*(dg*u+gc*f) for u,f in zip(cw,cd)]
    const=[-u for u in v];const[1]=1+lam
    lin=[-u for u in vd];lin[1]=-dd
    v[1]=dg-1;vd[1]=dd
    if withmat:
        # scalar variation via row recurrence
        rows=[[zero]*(K+2)]
        for z,d,g in zip(zs,ds,gs):
            h=[2*g*w(z)/q,zero]+[-T*g*u for u in chebrow(z)]
            rows.append([d*u+t+f+(z-Z)*p for u,t,f,p in zip(rows[-1],h,const,lin)])
        RR=mat(rows[2*(N-l):2*(N+r)+1:2])
    vals=[];mv=[];ns=[];linweights=[]
    pk=a(0)
    for xj in pts:
        t=q*(xj+a('.5'))-a('.5')
        xx=[];dd0=[];gg=[]
        for j in range(2*N):
            y,d,g=J(t)
            xx.append(t);dd0.append(d);gg.append(g)
            t=y.mid() if trypt else y
        wt=w(xj);h=tx(wt)
        vals.append((L(h)+zs[2*N]-t)/den)
        if withmat:
            m=one;u=zero;u0=zero;u1=zero
            # projection by means of powers of real orbit coordinates
            wgt=[]
            for z,d,g in zip(reversed(xx),reversed(dd0),reversed(gg)):
                u+=m*2*g*w(z)/q;u0+=m;u1+=m*(z-Z)
                wgt.append(-T*g*m)
                m*=d
            u+=m*(xj+a('.5'))
            # power moments converted to Chebyshev moments
            # for small n, accumulate directly
            moment=[u,zero]+[zero]*K
            for z,g in zip(reversed(xx),wgt):
                prev=one;curr=2*z
                moment[2]+=g;moment[3]+=g*curr
                for k in range(2,K):
                    prev,curr=curr,4*z*curr-prev
                    moment[k+2]+=g*curr
            direct=[zero,zero]+[p*(L.derivative()(h)*(-2*b*wt).exp()) for p in chebrow(xj)]
            mv.append([(p-t-u0*f-u1*l0)/den for p,t,f,l0 in zip(direct,moment,const,lin)])
            linweights.append([p(h)/den for p in basis])
    if display:print('spacing',float(den),'max uncertainty',max(float(v.rad()) for v in vals))
    rf=[gc-c,dg+lam]+(to_cheb*col(vals)).entries()
    if not withmat:return rf
    return rf,mat([v,vd]+(to_cheb*(mat(mv)+mat(linweights)*RR)).tolist())
def solve(Y,b,nit=6,display=False):
    tb=time.monotonic()
    for i in range(nit):
        r,D=steps(b,Y,gridpoint(b),True,display and i==nit-1)
        if i==0:Q=D.mid().inv().mid()
        if i==2 or i==4:Q=D.mid().inv().mid()
        dy=(Q*col(r)).entries()
        if display:print('trial',float(b),i,float(evec(r)),float(evec(dy)),float(norm1(Q)),round(time.monotonic()-tb,3),flush=True)
        Y=[(x-v).mid() for x,v in zip(Y,dy)]
    return Y
if __name__=='__main__' and sys.argv[1].isdigit():
    init(int(sys.argv[1]),int(sys.argv[2]))
    Y=seed()
    for b in sys.argv[3:]:Y=solve(Y,a(b),5,True)



def paramsamp(panel,count):
    lo,hi,*_=panel
    return [(a(lo+hi)+(lo-hi)*(a(2*j+1)*a.pi()/(2*count)).cos()).mid()/2000 for j in range(count)]
def predict(hist,b):
    # a local extrapolant at the next real node
    local=hist[-5:]
    if not local:return seed()
    y=col([zero]*len(local[0][1]))
    for u,w in local:
        t=one
        for v,f in local:
            if v!=u:t*=(b-v)/(u-v)
        y+=col(w)*t
    return y.mid().entries()
def fit(n,Kb,first,last):
    clock=time.monotonic()
    init(n,224)
    hist=[]
    root=Path(__file__).resolve().parent
    if first:
        Y=seed()
        b0=a(grid[first][0])/1000
        seedsteps=int(float(b0)/.01)+1
        for j in range(1,seedsteps+1):
            b=b0*j/seedsteps
            Y=solve(Y,b,6,False)
        hist=[(b0,Y)]
    for ip in range(first,last):
        panel=grid[ip]
        vals=[]
        m=zero
        for j,b in enumerate(paramsamp(panel,Kb)):
            Y=predict(hist,b)
            for it in range(6):
                f,D=steps(b,Y,panel[2:])
                dy=D.mid().solve(col(f).mid())
                Y=[(q-k).mid() for q,k in zip(Y,dy.entries())]
                if evec(dy.entries())<a('1e-33'):break
            require(evec(dy.entries())<a('1e-26'),'trial residual')
            vals.append(Y)
            hist.append((b,Y))
            hist=hist[-6:]
        dct=mat([[(-1)**i*(a(i*(2*j+1))*a.pi()/(2*Kb)).cos()*(2 if i else 1)/Kb for j in range(Kb)] for i in range(Kb)])
        pr=(dct*mat(vals)).mid().tolist()
        print('trial',ip,'b tail',[float(evec(row)) for row in pr[-4:]],'spatial',[float(evec(row)) for row in mat(pr).transpose().tolist()[-3:]],'elapsed',round(time.monotonic()-clock,2),flush=True)
        dyadic=[[int((t.mid()*2**184).floor().unique_fmpz()) for t in row] for row in pr]
        dst=root/('clock-'+str(ip)+'.json')
        out=dst.with_suffix('.tmp')
        out.write_text(json.dumps(dict(panel=panel,bits=184,coeff=dyadic),separators=(',',':')),encoding='ascii')
        out.replace(dst)
if __name__=='__main__' and sys.argv[1]=='fit':fit(*map(int,sys.argv[2:]))




def gettrial(ip):
    pp=json.loads((Path(__file__).resolve().parent/('clock-'+str(ip)+'.json')).read_text())
    require(tuple(pp['panel'])==grid[ip])
    return mat([[a(j)/2**pp['bits'] for j in r] for r in pp['coeff']])
def trialpt(ip,t):
    B=gettrial(ip)
    Y=[one,t]
    while len(Y)<B.nrows():Y.append(2*t*Y[-1]-Y[-2])
    y=(mat([Y])*B).entries()
    lo,hi,*_=grid[ip]
    b=(lo+hi+(hi-lo)*t)/2000
    return b,y+[zero]*(K+2-len(y))
def checktrial(ip,t,m=True):
    h=time.monotonic()
    b,Y=trialpt(ip,a(t))
    v=steps(b,Y,grid[ip][2:],m,True,False)
    if m:
        v,D=v
        Q=D.mid().inv().mid()
        print('matrix tests',ip,t,'1norm',float(norm1(Q)),float(norm1(eye(K+2)-Q*D)),'pre',float(evec((Q*col(v)).entries())))
    print('trial input',ip,t,'res',float(evec(v)),'elapsed',round(time.monotonic()-h,4),flush=True)
if __name__=='__main__' and sys.argv[1]=='check':
    init(116,352)
    for ip in map(int,sys.argv[2:]):checktrial(ip,0,True)


