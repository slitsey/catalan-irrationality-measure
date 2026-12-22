"""Ball arithmetic on the split profile near a nonreal critical point."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import A,B,P,T,M,ctx,sm,comp,ev,diff,time
from chart import cut, np
# Predictor seeds alone need the earlier reciprocal projections.
def cpl(a,b):return A(B(a),B(b))
def settings():
    global C,r,c,R,a0
    C=cpl('.831','-.164');r=B('.491');c=cpl('-.293','-.477');R=B('1.221')
    a0=cpl('.612446284766661','-.267121142507579')
def unpack(x,n):
    return [T(x[j*n:(j+1)*n]) for j in range(5)]+list(x[5*n:])
def flat(f,n):
    return [u for t in f[:5] for u in cut(t,n)]+list(f[5:])
def Qdiv(k,m):
    coeff=k.coeffs();g=[A(0)]*(len(coeff)-1)
    z=A(0)
    for i in range(len(coeff)-2,-1,-1):
        z=coeff[i+1]+m*z;g[i]=z
    return T(g)
def inputs(a,X):
    v,d,h,p,k,b,t,rho=X
    z=T([0,1]);w=C+r*z;y=c+R*z
    Pp=1+(w-1)*d
    u=[(Pp-C)/r,(p-C)/r,(-Pp-c)/R,(-p-c)/R,(a*w-c)/R,(a*y-c)/R,(h-c)/R]
    m1=(-1-c)/R;m2=(a-c)/R;bo=(b-c)/R
    return w,y,Pp,u,m1,m2,bo
def system(a,X,detail=False):
    v,d,h,p,k,b,t,rho=X
    w,y,Pp,u,m1,m2,bo=inputs(a,X)
    q=a*a
    vp,vf=comp(v,u[0]),comp(v,u[1])
    k2,k4,k5=[comp(k,u[j]) for j in [3,5,6]]
    D1=comp(Qdiv(k,m1),u[2]);D2=comp(Qdiv(k,m2),u[4])
    F=[v*d-q*vp,p+q*h*h*vf-1,-(d*D1+a*t*D2)/R,k2-t*k4,k5-rho*k,
       ev(h,bo)-b,ev(diff(k),bo)/R-1,ev(k,m1)-t*ev(k,m2)]
    if detail:return F,(u,vp,vf,k2,k4,k5,D1,D2,bo,m1,m2,w,y)
    return F
def magn(f):
    return sum(sm(z) for z in f[:5])+sum(abs(z) for z in f[5:])
def initial(n,m):
    import local as loc
    g=loc.parameters(0,None);a=complex(a0)
    x=loc.calc(a,loc.init(16))[0]
    X=loc.solve0(a,loc.init0(a,x,24,g),g)
    for j in [56,m]:X=loc.solve0(a,loc.grow(X,j),g)
    return unpack(list(map(A,loc.grow(X,n))),n)
def test(n,m):
    ctx.prec=220;ctx.cap=n;settings();X=initial(n,m)
    t=time.time();F,Y=system(a0,X,True)
    print('time',time.time()-t,'precision',ctx.prec,'cap',ctx.cap,flush=True)
    print('input norms',list(map(lambda f:float(sm(f)),Y[0])))
    print('full',magn(F),'by rows',[float(sm(f)) for f in F[:5]])
    print('radii',sum(z.rad() for z in flat(F,n)))
    print('tail scales',[[float(sm(u,B(d))) for u in Y[0]] for d in ['1.06','1.10','1.12']])
if __name__=='__main__':test(*map(int,sys.argv[1:]))
