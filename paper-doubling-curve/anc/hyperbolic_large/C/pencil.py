"""Power-series realization of the inverse-profile pencil. Truncation is not a test."""
import sys,os,time
sys.dont_write_bytecode=True
sys.path.insert(0,'C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs')
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from flint import arb as a, arb_poly as pol, arb_series as ser, arb_mat as mat, ctx
ctx.prec=96
def conf(n,r):
    global N,R,x,one,ev
    N=n;R=a(r);ctx.cap=N
    x=pol([0,1]); one=pol([1]);ev=mat([[R**(-i) for i in range(N)]+[0]])
def coeff(p):return [p[j] for j in range(N)]
def pt(p):return pol([v.mid() for v in p.coeffs()])
def head(U,l,d):
    # U in x=s/R, projections in degrees below N
    q=l.exp(); v=1/d; lam=(l*v).exp()
    b=U(-lam*x)
    P=pol((ser(b.coeffs())**v).coeffs())
    Z=P*(1/R)
    p=one
    T=[]; F=pol([]);D=pol([])
    for j in range(N):
        D+=p*(U[j+1]*(j+1))
        F+=p*U[j]
        T.append(p*(1/q))
        p=(p*Z).truncate(N)
    C=pol((ser(D.coeffs())*ser(P.coeffs())/ser(b.coeffs())).coeffs())*(v/(R*q))
    J=F*(1/q)-C*b.derivative()*x*v
    return mat([coeff(t+C.left_shift(j)*(-lam)**j) for j,t in enumerate(T)]+[[-w for w in coeff(J)]]).transpose(),coeff(U-F*(1/q))+[U(1/R)],P,C,J
def gen(U,l,d,nit=8):
    Id=mat([[int(i==j) for j in range(N+1)] for i in range(N)]+ev.tolist())
    for _ in range(nit):
        H,f,*_=head(U,l,d)
        M=Id-mat(H.tolist()+[[0]*(N+1)])
        corr=M.mid().solve(mat(N+1,1,[u.mid() for u in f]))
        U=pt(U-pol(corr.entries()[:-1])); l=(l-corr[N,0]).mid()
    return U,l
def start():return pol([a('.63'),-R*a('.70'),R*R*a('.02')]),a('-1.8345')
def size(p):return sum([v.abs_upper() for v in p.coeffs()],a(0)).upper()
def arrays(U,l,d):
    H,f,P,C,J=head(U,l,d)
    Z=np.array(H.tolist(),float)
    I=np.identity(N+1); I[-1]=np.array(ev.entries(),float)
    I[:-1,-1]=-Z[:,-1]
    T=np.zeros_like(I); T[:-1,:-1]=Z[:,:-1]
    return I,T,P,C,J
def diag(U,l,d):
    I,T,P,C,J=arrays(U,l,d)
    m=lambda A:np.linalg.norm(A,1)
    D=np.linalg.solve(I,T)
    w,r=np.linalg.eig(D)
    i=np.argmax(abs(w));delta=w[i].real
    proj=np.outer(r[:,i],np.linalg.inv(r)[i]).real
    B=D-delta*proj
    A=np.linalg.inv(I)
    tail=m(proj@A)/(delta-1)
    f=np.eye(N+1)-proj
    for j in range(20):
        tail+=m(f@A)
        f=B@f
    b=U(-x*(l/d).exp());mask=size(b)-abs(b[0])
    print('d %.4f L %.6g lam %.5f b %.3g p %.5f C %.4f j %.3f U %.3g tail %.3g inv %.4g 1i %.3g pow4 %.3g delta %.4f next %.4f'%(float(d),-float(l),float((l/d).exp()),float(mask/b[0]),float(size(P)/R),float(size(C)),float(size(J)),float(size(U)),float(abs(U[N-1])),tail,m(np.linalg.inv(I-T)),m(np.linalg.matrix_power(B,4)),delta,sorted(abs(w))[-2]),flush=True)
if __name__=='__main__' and sys.argv[1].isdigit():
    conf(int(sys.argv[1]),sys.argv[2])
    U,l=start()
    for d in sys.argv[3:]:
        U,l=gen(U,l,a(d))
        diag(U,l,a(d))

def err(r):return a(0,r.abs_upper())
def mag(x):return x.abs_upper()
Z0=a(0)
def absv(v): return [mag(u) for u in v]
def normtail(p,k):return size(p.right_shift(k))
def require(t,msg='check'):
    if not t: raise ValueError(msg)
class W:
    # polynomial below N, plus tail starting in degree N
    def __init__(self,p,h=Z0):
        self.p=p.truncate(N); self.h=(normtail(p,N)+h).upper()
        self.n=(size(self.p)+self.h).upper()
    def __add__(self,o):
        if not isinstance(o,W): o=W(pol([o]))
        return W(self.p+o.p,self.h+o.h)
    def __sub__(self,o):return self+o*(-1)
    def __mul__(self,o):
        if not isinstance(o,W):return W(self.p*o,self.h*mag(a(o)))
        return W(self.p*o.p,self.h*o.n+(self.n-self.h).upper()*o.h)
    def expand(self,h): # error in arbitrary degrees
        if h.is_zero():return self
        return W(self.p+pol([err(h)]*N),self.h+h)
def power(U,tail,l,d):
    v=1/d;lam=(l*v).exp()
    b=U(-lam*x)
    require(b[0]>0 and lam<1 and (N+1)*lam<N,'B0 or lambda')
    db=b.derivative()
    beta=tail*lam**N
    I=pol(ser(b.coeffs()).inv().coeffs())
    e=normtail(b*I,N)+size(I)*beta
    require(e<1,'inverse')
    I=W(I,size(I)*e/(1-e))
    # log(B)' through N-2, and the whole remaining norm
    g=I*W(db*x,beta*N)
    L=W(pol(ser(b.coeffs()).log().coeffs()),g.h/N)
    P=pol((ser(b.coeffs())**v).coeffs())
    H=g*v
    require(H.n<N,'power')
    rt=(W(P)*H).h/(N-H.n)
    P=W(P,rt)
    return lam,P,I,L,W(db*x,beta*N)
def col(u):return mat(len(u),1,u)
def under(U,l,d,tail=Z0):
    lam,P,I,L,db=power(U,tail,l,d)
    v=1/d; qi=(-l).exp(); p=P*(1/R); r=p.n
    require((N+1)*r<N,'P disk')
    pw=W(one); F=W(pol([])); D=W(pol([])); T=[]
    for j in range(N):
        F=F+pw*U[j]
        D=D+pw*(U[j+1]*(j+1))
        T.append(pw*qi)
        pw=pw*p
    F=F.expand(tail*r**N)
    D=D.expand(tail*N*r**(N-1))
    C=D*P*I*(qi*v/R)
    J=F*qi-C*db*v
    fd=D*P*L*(qi*v*v/R)+C*db*(v*v*l)
    # low residual, high residual
    res=W(U)-F*qi
    HH=[]; low=[]; wt=a(1)
    for j in range(N):
        h=T[j]+W(C.p.left_shift(j)*wt,C.h*mag(wt))
        low.append(coeff(h.p));HH.append(h.h);wt*=-lam
    low.append([-e for e in coeff(J.p)]);HH.append(J.h)
    # componentwise bound on images of the entire tail
    top=mag(qi)*r**N
    bottom=top+C.n*mag(lam)**N
    high=[top]*N+[R**(-N)]
    return (mat(low).transpose(), HH+[bottom],high,col(coeff(res.p)+[U(1/R)]),res.h,col(coeff(fd.p)+[Z0]),fd.h,(float(r),float(C.n),float(P.h)))
def lift(U,l,radii):
    return (U+pol([err(t) for t in radii[:N]]),l+err(radii[N]),a(radii[-1]))
def initM(H):
    I=mat([[int(i==j) for j in range(N)]+[-H[i,N]] for i in range(N)]+ev.tolist())
    T=mat([[H[i,j] for j in range(N)]+[0] for i in range(N)]+[[0]*(N+1)])
    return I,T
def ri(M):return mat(M.nrows(),M.ncols(),absv(M.entries()))
def rad(M):return mat(M.nrows(),M.ncols(),[x.rad() for x in M.entries()])
def eye(k):return mat([[int(i==j) for j in range(k)] for i in range(k)])
def circle(A,T,kk=4):
    # Trial Laurent matrices. Only their residual matters.
    I=np.array(A.tolist(),float); t=np.array(T.tolist(),float)
    Inv=np.linalg.inv(I); D=Inv@t
    v,V=np.linalg.eig(D)
    j=np.argmax(abs(v));delta=v[j].real
    P=np.outer(V[:,j],np.linalg.inv(V)[j]).real
    F=np.eye(N+1)-P; B=D-delta*P
    fromfloat=lambda Y:mat(Y.tolist())
    K=[fromfloat((-delta**float(-i))*(P@Inv)) for i in range(4,0,-1)]
    for j in range(kk):
        K.append(fromfloat(F@Inv))
        F=B@F
    acc=mat(N+1,N+1); S=mat(N+1,N+1); C=mat(N+1,N+1)
    for i,y in enumerate(K):
        S+=ri(y)
        acc+=ri(y*A-C-(eye(N+1) if i==4 else mat(N+1,N+1)))
        C=y*T
    return S,acc+ri(C)
def aug(top,right,bot):
    return mat([v+[w] for v,w in zip(top.tolist(),right.entries())]+[bot])
def amp(M):
    # Numerical suggestion only, comparison in Arb
    m=np.array(M.tolist(),float)
    v=np.linalg.solve(np.eye(len(m))-m,np.ones(len(m)))
    if np.min(v)<=0: return 1+max(abs(np.linalg.eigvals(m)))
    h=col(v.tolist())
    return max(float((w/r).upper()) for w,r in zip((M*h).entries(),h.entries()))
def show(U,l,d,radius,debug=1):
    h=a(radius); box=d+err(h)
    H,hh,high,f,fh,fd,fdh,dat=under(U,l,d)
    A,T=initM(H); A=A.mid();T=T.mid()
    Q=(A-T).inv().mid(); require((A-T).is_finite() if hasattr(A,'is_finite') else Q[0,0].is_finite())
    ID=eye(N+1)
    S,base=circle(A,T)
    delta=(Q*f).entries()
    slope=-(Q*fd)
    sl=slope.mid().entries()
    cen=absv(delta)+[fh]
    if debug>1:print('data',dat,'q0',float(sum(cen)),'dir',float(sum(absv(sl))),'sr',amp(aug(base,S*col(high),hh)))
    # bound on the predictor path
    c=absv(sl)+[Z0]
    radpath=[(j*h).upper() for j in c]
    U1,l1,t1=lift(U,l,radpath)
    Hp,hp,cap,_,_,dd,dh,_=under(U1,l1,box,t1)
    Ap,Tp=initM(Hp)
    ff=(Q*(dd+(Ap-Tp)*col(sl))).entries()
    Y=[(b+h*mag(s)).upper() for b,s in zip(cen,ff)]+[(fh+h*(dh+sum(a1*a2 for a1,a2 in zip(c,hp)))).upper()]
    if debug>1:print('Y',float(sum(Y)),float(Y[-1]),'h',float(h))
    B0=ri(Q)
    radii=Y
    for it in range(5):
        U2,l2,t2=lift(U,l,[(s+r).upper() for s,r in zip(radpath,radii)])
        H2,h2,cap2,_,_,_,_,data=under(U2,l2,box,t2)
        A2,T2=initM(H2)
        B=aug(ri(ID-Q*(A2-T2)),B0*col(cap2),h2)
        if debug>1:print('iter',it, 'amp',amp(B),'ball',float(sum(radii)),data)
        req=[(r+w).upper() for r,w in zip(Y,(B*col(radii)).entries())]
        if all(y<x for y,x in zip(req,radii)):
            # triangle bound for all phases
            test=aug(base+S*(ri(A2-A)+ri(T2-T)),S*col(cap2),h2)
            b=np.array(test.tolist(),float)
            t=np.linalg.solve(np.eye(N+2)-b,np.ones(N+2))
            z=col(t.tolist())
            cert=all(x>0 and y<x for x,y in zip(z.entries(),(test*z).entries()))
            if debug:print('root',float(d),float(h),it,'spec',cert,amp(test),'ru',float(sum(radii)),'tail',float(radii[-1]),'speed',float(sum(c)))
            return cert,U2,l2,t2
        b=np.array(B.tolist(),float)
        z=np.linalg.solve(np.eye(N+2)-b,np.array(Y,float)+1e-28)
        require(np.min(z)>0,'comparison %.5g'%max(abs(np.linalg.eigvals(b))))
        radii=[a(float(j*1.2)) for j in z]
    raise ValueError('radii')
if __name__=='__main__' and sys.argv[1]=='probe':
    conf(int(sys.argv[2]),sys.argv[3])
    U,l=start()
    for d in sys.argv[5:]:
        U,l=gen(U,l,a(d))
        try:show(U,l,a(d),sys.argv[4],2)
        except ValueError as e: print('failure',d,e)

def identify(U,l,h,d):
    v=1/d; lam=(l*v).exp(); q=l.exp()
    require(q>0 and q<1 and R>1 and l<0 and d>1 and (N+1)<N*R,'scale')
    def val(s):return U(s/R)+err(h*(mag(s)/R)**N)
    def deriv(s):
        require((N+1)*mag(s)<N*R,'slope domain')
        return U.derivative()(s/R)/R+err(h*N/R*(mag(s)/R)**(N-1))
    require(val(lam*lam)>q,'gap')
    require(val(Z0)>0 and val(Z0)<1,'c')
    near=val(-lam)**v
    require(near>0 and near<R,'P(1)')
    er=max(a(1),near.upper())
    require(er*(N+1)<R*N,'extend')
    # cover [-1,er] to validate U monotonicity
    for i in range(16):
        s=-1+(er+1)*(a(2*i+1)+err(a(1)))/32
        require(deriv(s)<0,'monotonicity')
    for i in range(16):
        s=-lam+(1+lam)*(a(2*i+1)+err(a(1)))/32
        b=val(-lam*s)
        require(b>0,'positive')
        p1=-v*lam*deriv(-lam*s)*b**(v-1)
        require(p1**2+lam**2<1,'Schwarzian')
def runsegment(lo,hi,step,n,r,limit):
    clock=time.monotonic()
    conf(n,r)
    require(hi>lo and (hi-lo)%step==0 and step>0)
    u,l=start()
    for trial in range(2000,lo,500):
        u,l=gen(u,l,a(trial)/1000,6)
    count=0;seen=0
    def check(aa,bb,u,l,depth):
        nonlocal count,seen
        seen+=1
        require(seen<=limit,'cell cap')
        d=a(aa+bb)/(2*1000000);h=a(bb-aa)/(2*1000000)
        u,l=gen(u,l,d,6 if count==0 else 3)
        try:
            cert,U,L,H=show(u,l,d,h,0)
            require(cert,'spectrum')
            identify(U,L,H,d+err(h))
            count+=1
        except ValueError as e:
            if depth==0:
                print('stop at',aa,bb,str(e),flush=True)
                raise
            mid=(aa+bb)//2
            u,l=check(aa,mid,u,l,depth-1)
            u,l=check(mid,bb,u,l,depth-1)
        return u,l
    for i in range(lo,hi,step):
        u,l=check(i*1000,(i+step)*1000,u,l,5)
    print('COVER PASS',lo,hi,'in thousandths, initial step',step,'N,R',n,r,'leaves',count,'visits',seen,'seconds',round(time.monotonic()-clock,2),flush=True)
    return count,seen
if __name__=='__main__' and sys.argv[1]=='cover':
    lo,hi,step,n,r,cap=sys.argv[2:]
    runsegment(int(lo),int(hi),int(step),int(n),r,int(cap))




