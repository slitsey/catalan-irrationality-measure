"""Outward enclosures for the two complex polynomials and their residuals."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import chart as ch
from chart import A,B,P,T,M,ctx,comp,norm,ev,diff,unpack,spectral,chart,time
ctx.prec=144
ch.constants()
from chart import C,R,S,alpha
def load(m):
    with open('data%d.txt'%m) as f:
        n,h,mm,N,r,b=f.readline().split()
        assert int(mm)==m
        data=[[B(a) for a in l.split()] for l in f]
    assert len(data)==223 and (int(n),int(h),int(N))==(40,32,512)
    assert all(len(row)==256 for row in data)
    return data,B(r),B(b)
def samples(data,M,t):
    powers=[B(t)**i for i in range(256)]
    rows=[A.dft([v*w for v,w in zip(d,powers)]+[0]*(M-256)) for d in data]
    return zip(*(v[:M//2+1] for v in rows))
def maxv(a,b):return B(a).max(B(b)).upper()
def pretty(v):return ' '.join('%.6g'%float(y) for y in v)
def sm(f,r=1):
    a=B(0)
    for v in reversed(f.coeffs()):a=a*r+abs(v)
    return a.upper()
def mag(coef,r):
    a=B(0)
    for v in reversed(coef):a=a*r+v
    return a.upper()
def series_mass(f,r):
    return [abs(b)*r**i for i,b in enumerate(f.coeffs())]
def at(X,a,n,h,m,prec,outer=False):
    ctx.cap=prec
    c=chart(X,a,n,h)
    g,H,v,d,t,o,rho,u,inner,hd,gp,V,F=c
    # Omitted spatial tails of the finite operations. Bounds at a second radius
    # are propagated with the difference estimate for each truncated argument.
    D=B('1.6') if not outer else B('1.22')
    l=[sm(x,D) for x in u]
    g1=diff(g);g2=diff(g1);H1=diff(H);H2=diff(H1)
    im=[sm(x,D) for x in inner]
    du=[B(0)]*3
    di=[]
    for i in range(4):
        f=H if i<3 else g
        j=i if i<3 else 4
        # bound full composition using its input. Truncation at a larger radius
        # is bounded again at the working radius by D^-prec.
        big=sm(f,l[j])
        di.append(big)
        du.append((big*big+C)/R)
    du.append(B(0))
    # For nested polynomials a direct majorant may be poor. Improve each full
    # inner norm at D using a second radius and the retained coefficients.
    E=D+B('.07')
    def innerbounds(E):
        z=[sm(x,E) for x in u[:3]]
        y=[sm(H,x) for x in z]
        y.append(sm(g,(y[1]**2+C)/R))
        return y
    we=innerbounds(E)
    for i in range(4):
        di[i]=(im[i]+we[i]*(D/E)**prec).upper()
        du[i+3]=(l[i+3]+(we[i]**2+C)/R*(D/E)**prec).upper()
    ds=[l[i] if i<3 or i==7 else du[i] for i in range(8)]
    us=[sm(x) if i<3 or i==7 else sm(x)+ds[i]*D**(-prec) for i,x in enumerate(u)]
    if outer:return us
    bound=[sm(g,j) for j in ds[3:]]
    fg=sm(g)+sm(H)+sum(bound)*(1+1/abs(a)+1/abs(a)**2)
    shape=sum(map(abs,F))+fg*D**(-prec)
    Z=X[2*n+h-1:]
    k,j,y,e=unpack(Z,n,h,True)
    # Evaluate all retained residual coefficients through degree prec-1.
    N=comp(g,u[6])-a*g
    W=comp(g,u[5])+comp(g,u[7])
    Y=H-comp(g,u[3])
    shape+=sum(abs(N[i])/abs(a)+abs(W[i])/abs(a*a) for i in range(n,prec))+sum(abs(Y[i]) for i in range(h,prec))
    J,Hj,L=ch.lin(c,a,k,j,y,e,m)
    U=J-e*k-Z[-1]*V
    spectral0=sm(U)+sum(abs(Hj[i]) for i in range(2,prec))+sm(L)+abs(ev(k,alpha))+abs(ev(k,-C/R)-1)
    rr=abs(2*ev(diff(k),alpha)*rho/R)
    hu=[ds[0]*rr,abs(rho)**2/S*(sm(y,D)+2*rr*sm(t*v,D)),abs(rho)/S*(sm(y,D)+(m+2)*rr*sm(t*v,D))]
    hc=[sm(j,ds[i])*(abs(t) if i==1 else 1)+sm(H1,ds[i])*hu[i] for i in range(3)]
    kb=[sm(k,x) for x in ds[3:]]
    gh=[2*di[i]*sm(g1,ds[i+3])/R for i in range(4)]
    bigJ=abs(t)*kb[3]+gh[3]*(abs(t)*kb[1]+gh[1]*hc[1])
    bigS=bigJ+sm(k,D)*abs(e)+sm(V,D)*abs(Z[-1])+sm(j,D)+kb[0]+gh[0]*hc[0]+kb[2]+kb[4]+gh[2]*hc[2]
    sp=spectral0+bigS*D**(-prec)
    return us+[shape,sp,fg*D**(-prec),bigS*D**(-prec)]+ds
def run(m,M,t,prec):
    data,r,b=load(m);s=time.time()
    v=None
    for i,X in enumerate(samples(data,M,t)):
        z=B(t)*A(-2*B(i)/M).exp_pi_i();a=-r*z/(1+b*(1-z))
        row=at(list(X),a,40,32,m,prec,t!='1')
        if v is None:v=row
        else:v=[maxv(x,y) for x,y in zip(v,row)]
        if i%128==0:print(m,t,i,round(time.time()-s,2),pretty(v),flush=True)
    print('MAX',m,t,M,prec,*[x.str(9) for x in v],flush=True)
    return v
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
