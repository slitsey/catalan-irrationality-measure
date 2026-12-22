"""Transport from the attracting to the repelling inverse time.
Candidates use high precision midpoints. All tested quantities use integer pairs.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from match import *
from flint import acb,arb,acb_poly,ctx
from fractions import Fraction as F
ctx.prec=420
data=load()
q,g,_,_,_,_=mapjet(data,0)
p,r=g[:2]
A,B=[list(map(int,f.coeffs())) for f in (p,r)]
Ap,Bp,App=[[j*x for j,x in enumerate(v) if j] for v in (A,B,[j*x for j,x in enumerate(A) if j])]
d=int(D); b=384
unit=(d,0); half=(d//2,0);zero2=(0,0)
def plus(z,w):return z[0]+w[0],z[1]+w[1]
def neg(z):return -z[0],-z[1]
def minus(z,w):return z[0]-w[0],z[1]-w[1]
def norm2(z):return z[0]**2+z[1]**2
def l1(z):return abs(z[0])+abs(z[1])
def prod(z,w):
    a,h=z;x,y=w
    return (a*x-h*y)>>b,(a*y+h*x)>>b
def div(z,w):
    a,h=z;x,y=w
    l=x*x+y*y
    return ((a*x+h*y)<<b)//l,((h*x-a*y)<<b)//l
def ev(v,z):
    x,y=z;a=h0=0
    for k in reversed(v):
        a,h0=k+((a*x-h0*y)>>b),(a*y+h0*x)>>b
    return a,h0
def cp(z):return complex(z[0]/d,z[1]/d)
def at(t):return tuple(int((a.mid()*d).floor().unique_fmpz()) for a in [t.real,t.imag])
def ac(z):return acb(arb(z[0])/d,arb(z[1])/d)
def pairs(v):return list(map(int,v.coeffs()))
def start():
    y=(-D//2,Z(0),Z(0),Z(0))
    nodes=[]
    for j in range(2*(n+h)):
        y=point(g,y);y=(y[0]-D//2,*y[1:])
        if (j+1)%2==0 and j+1>=2*(n-h):nodes.append(y)
    P,Q=interpolation(nodes)[:2]
    return [pairs(t) for t in [P,Q,P.derivative(),Q.derivative()]]
pol=start()
ga=acb_poly([arb(t)/d for t in A])
gp=ga.derivative()
N=320
m=16
center=int(data['base'][1])
def inverse_poses(z):
    x=ac(z)
    c=acb(2*arb(center)/d-1)
    yield z
    for j in range(2*(n+N+h)):
        y=c-x
        for _ in range(14):
            t=((ga(y)-x-acb('.5'))/gp(y)).mid()
            y=(y-t).mid()
            if abs(t)<arb('1e-98'):break
        x=y
        yield at(x)
def vels(X):
    return tuple(sum((x[k]-X[h][k])*(-1)**(abs(i-h)+1)*comb(2*h,i)//(i-h)
                     for i,x in enumerate(X) if i!=h)//comb(2*h,h) for k in (0,1))
def sample(s,show=False):
    x,u,w,t=[ev(P,s) for P in pol]
    x0=x
    Y=[];V=[]
    j0=2*(n+N)
    maxu=maxw=maxt=maxpos=maxc=maxerr=0;minp=2*d*d
    prefix=unit;maxpre=0;minpre=10*d*d
    for j,y in enumerate(inverse_poses(x)):
        assert 10000*(-1)**(j+1)*y[1]>d
        if j:
            maxerr=max(maxerr,l1(minus(ev(A,y),plus(x,half))))
            a=ev(Ap,y)
            minp=min(minp,norm2(a))
            u=div(minus(u,ev(B,y)),a)
            b1=plus(ev(Bp,y),prod(ev(App,y),u))
            w=div(w,a)
            t=div(minus(t,prod(b1,w)),a)
            prefix=prod(prefix,a)
        maxpre=max(maxpre,norm2(prefix));minpre=min(minpre,norm2(prefix))
        maxpos=max(maxpos,norm2(y));maxc=max(maxc,norm2(minus(y,(center-d//2,0))))
        maxu=max(maxu,l1(u));maxw=max(maxw,l1(w));maxt=max(maxt,l1(t))
        x=y
        if j==j0:
            X,U,W,T=x,u,w,t
        if j>=j0-2*h:
            assert norm2(prefix)>d*d//4
        if j>=j0-2*h and j%2==0:
            Y.append(x);V.append(u)
    assert 13*d*d<10*norm2(prefix) and norm2(prefix)<4*d*d
    for y in Y:
        assert abs(y[0]-center+d//2)*1000<3*d and -43*d<1000*y[1]<-34*d
    a=vels(Y[::-1]);a1=vels(V[::-1])
    k=div(W,a)
    k1=div(minus(T,prod(k,a1)),a)
    assert 2*maxpos<d*d and 4*maxc<d*d
    assert minp*10>d*d and minpre*1600000>d*d and maxpre<4*d*d
    assert maxu<50*d and maxw<d and maxt<2*d and maxerr*10**90<d
    assert 5*d<100000*l1(a)<10*d and norm2(a)*10**10>25*d*d
    assert abs(X[0]-center+d//2)*1000<2*d and -39*d<1000*X[1]<-37*d
    assert l1(a1)<d and l1(k)<2*d and l1(k1)<d
    if show:
        print('sample',cp(s),'start',cp(x0),'terminal',cp(X),'speed',cp(a),'transition',cp(k),cp(k1),flush=True)
        print('bounds',[(v/d**2)**.5 for v in [maxc,maxpos,minp,minpre,maxpre]],maxu/d,maxw/d,maxt/d,maxerr/d,flush=True)
    phase=mp.exp(2j*mp.pi*mp.mpc(val(s[0]),val(s[1])))/(2j*mp.pi)
    phase=int(rd(phase.real)),int(rd(phase.imag))
    # Independently verify the constants for the 16 Fourier weights.
    # Machin series, then Taylor for exp(2 pi i s). All remainders are bounded in the text.
    if s[1]==-4*d:
        pi=16*int(st.arctan(D//5,-1))-4*int(st.arctan(D//239,-1))
        z=(-2*pi*s[1]//d,2*pi*s[0]//d)
        t=v=unit
        for j in range(1,241):
            t=tuple(x//j for x in prod(t,z))
            v=plus(v,t)
        assert l1(minus(phase,div(v,(0,2*pi))))*10**80<d
    return prod(phase,minus(k,unit)),prod(phase,k1)
if __name__=='__main__':
    H=sample((0,-5*d//2),True)
    print('control',list(map(cp,H)),flush=True)
    ans=[zero2,zero2]
    for j in range(m):
        H=sample(((2*j-m)*d//(2*m),-4*d),j in [0,m//2])
        ans=[plus(x,y) for x,y in zip(ans,H)]
        log('node',j,*map(cp,H))
        if j==0 and 'probe' in sys.argv:break
    print('averages',[cp(z)/m for z in ans])
    if 'probe' not in sys.argv:
        for z,(a,b1) in zip(ans,[(-392217,-84493714),(-29507158,-10676518)]):
            assert abs(10**9*z[0]-a*m*d)+abs(10**9*z[1]-b1*m*d)<2*m*d
        print('PASS orbit defects and first Fourier sums')
