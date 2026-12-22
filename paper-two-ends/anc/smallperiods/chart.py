"""Algebra of the centered chart and its lifted fixed-t eigenvector."""
import os, sys, time
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
# python-flint and NumPy must be importable. If they are installed in a
# separate folder, put its path in the environment variable ANC_PYLIBS.
if os.environ.get('ANC_PYLIBS'): sys.path.insert(0,os.environ['ANC_PYLIBS'])
from flint import acb as A,arb as B,acb_poly as P,acb_series as T,acb_mat as M,ctx
import numpy as np
import center
def constants():
    global C,R,S,alpha
    C,R,S=B(45)/100,B(11)/10,B(46)/100
    alpha=(1-C)/R
def power(m,k=0,z=1):return T([0]*k+[z],prec=m)
def comp(f,u):
    b=P(f.coeffs())(P([u[0],1])).truncate(u.prec)
    return T(b.coeffs(),prec=u.prec)(T([0]+u.coeffs()[1:],prec=u.prec))
def cut(z,n):return [z[i] for i in range(n)]
def diff(z):return T(z.derivative().coeffs(),prec=z.prec)
def ev(z,x):return P(z.coeffs())(x)
def norm(z,r=1):return sum(abs(b)*r**i for i,b in enumerate(z.coeffs()))
def unpack(X,n,h,sp=False):
    return T(X[:n]),T(([0,0] if sp else [-1,S])+X[n:n+h-2]),T(X[n+h-2:n+h-2+n]),X[2*n+h-2]
def chart(X,a,n,h):
    g,H,v,d=unpack(X,n,h)
    v=v[0]+a*(v-v[0])
    t=a*d
    gp=diff(g);hp=diff(H)
    o=-2*ev(gp,alpha)/R
    rho=1/o
    z=T([0,1]);x=C+R*z
    args=[rho*z,rho*rho*v/S,rho*t*v/S]
    inner=[comp(H,w) for w in args]
    hd=[comp(hp,w) for w in args]
    args+=[(y*y-C)/R for y in inner]
    inner.append(comp(g,args[4]))
    args+=[(inner[3]**2-C)/R,(a*a*x-C)/R]
    gp2=[2*y*comp(gp,args[i+3])/R for i,y in enumerate(inner)]
    Y,J,L,Q=[comp(g,args[i]) for i in (3,6,5,7)]
    N=J-a*g
    W=Q+L
    F=[N[0]]+[-N[i]/a for i in range(1,n)]+[H[i]-Y[i] for i in range(2,h)]+[W[0]]+[W[i]/(a*a) for i in range(1,n)]+[ev(g,alpha)+1]
    V=2*x*gp/R-g
    return (g,H,v,d,t,o,rho,args,inner,hd,gp2,V,F)
def lin(c,a,k,j,y,e1,m=-1):
    g,H,v,d,t,o,rho,u,inner,hd,gp2,V,_=c
    r=2*ev(diff(k),alpha)*rho/R
    if m<0:
        dt=a*e1
        dv=y[0]+a*(y-y[0])
        U=[u[0]*r,(rho**2/S)*(2*v*r+dv),rho/S*(t*dv+(dt+t*r)*v)]
    else:
        U=[u[0]*r,(rho**2/S)*(2*t*v*r+y),rho/S*(y+(m+2)*t*v*r)]
    A0,B0,C0=[comp(j,u[i])*(t if i==1 and m>=0 else 1)+hd[i]*U[i] for i in range(3)]
    z=t if m>=0 else 1
    Y=comp(k,u[3])+gp2[0]*A0
    J=z*comp(k,u[6])+gp2[3]*(z*comp(k,u[4])+gp2[1]*B0)
    L=comp(k,u[5])+gp2[2]*C0+comp(k,u[7])
    return J,j-Y,L
def spectral(c,a,n,h,Z,m):
    k,j,y,e=unpack(Z,n,h,True)
    J,H,L=lin(c,a,k,j,y,e,m)
    U=J-e*k-Z[-1]*c[-2]
    return cut(U,n)+cut(H,h)[2:]+cut(L,n)+[ev(k,alpha),ev(k,-C/R)-1]
def num(v):return np.array([complex(x) for x in v])
def cnc(f,n):return num(cut(f,n))
def matparts(c,a,n,h,m=-1):
    g,H,v,d,t,o,rho,u,inner,hd,gp,V,_=c
    p=2*n+h-1
    I=np.eye(p+int(m>=0),dtype=complex)
    B0=I[:n];Bh=np.vstack([np.zeros((2,len(I))),I[n:n+h-2]])
    Bv=I[n+h-2:n+h-2+n].copy()
    be=I[p-1]
    def op(f,z,N):return center.times(cnc(f,N),z)
    def arg(i,N):
        D=Bh if i<3 else B0
        return center.basis(cnc(u[i],N),len(D))@D
    q=np.arange(n);j=complex(alpha)**q@B0
    r=complex(2*rho/R)*(q*complex(alpha)**(q-1))@B0
    def row(x):return np.outer(cnc(x,n),r)
    D0=arg(0,h)+np.outer(cnc(hd[0]*u[0],h),r)
    Y=Bh-arg(3,h)-op(gp[0],D0,h)
    if m<0:
        Bv[1:]*=complex(a)
        D1=arg(1,n)+op(hd[1]*rho**2/S,Bv+2*row(v),n)
        D2=arg(2,n)+op(hd[2]*rho/S,complex(t)*(Bv+row(v))+np.outer(cnc(v*a,n),be),n)
    else:
        D1=complex(t)*arg(1,n)+op(hd[1]*rho**2/S,Bv+2*row(v*t),n)
        D2=arg(2,n)+op(hd[2]*rho/S,Bv+(m+2)*row(t*v),n)
    zz=complex(t) if m>=0 else 1.
    J=zz*arg(6,n)+op(gp[3],zz*arg(4,n)+op(gp[1],D1,n),n)
    L=arg(5,n)+arg(7,n)+op(gp[2],D2,n)
    if m<0:
        J-=complex(a)*B0;J[1:]/=-complex(a);L[1:]/=complex(a)**2
        return np.vstack([J,Y[2:],L,j])
    J-=np.outer(cnc(V,n),I[-1])
    return np.vstack([J,Y[2:],L,j,complex(-C/R)**q@B0])
def guess(D,n,h):
    # Eliminate the two composition rows and endpoint value before eigenanalysis.
    p=2*n+h-1
    # The two endpoint rows follow the three blocks of series.
    j=np.arange(n)
    # use constant as eliminated coefficient for a well-conditioned projection
    E=np.vstack([-complex(alpha)**j[1:],np.eye(n-1)])
    A=D[:p-1][:,list(range(p-1))+[p]].copy()
    Z=np.vstack([np.linalg.solve(A[n:,n:-1],-A[n:,:n]@E),np.zeros(n-1)])
    # Include the scalar multiplying V via k(1)=0 on the image.
    proj=complex(alpha)**j
    T0=A[:n,:n]@E+A[:n,n:]@Z
    Z[-1]=-proj@T0/(proj@A[:n,-1])
    W=T0+np.outer(A[:n,-1],Z[-1])
    eig,VV=np.linalg.eig(W[1:])
    i=np.argmax(abs(eig))
    k=E@VV[:,i]
    v=Z@VV[:,i]
    L=(complex(-C/R)**j)@k
    return np.r_[k/L,v[:-1]/L,eig[i],v[-1]/L]
def jacE(D,Z,n):
    U=D.copy()
    U[:n,:n]-=np.eye(n)*complex(Z[-2]);U[:n,-2]=-num(Z[:n])
    return U
def refine(W,F,D):
    err=num(F)
    return [(b-A(complex(z))).mid() for b,z in zip(W,np.linalg.solve(D,err))],max(abs(err))
def sample(X,a,n,h,m):
    X=list(map(A,X))
    for i in range(8):
        c=chart(X,a,n,h)
        X,err=refine(X,c[-1],matparts(c,a,n,h))
        if err<1e-29:break
    assert err<1e-22,err
    if m<0:return X
    D=matparts(c,a,n,h,m)
    Z=list(map(A,guess(D,n,h)))
    for j in range(5):
        Z,err=refine(Z,spectral(c,a,n,h,Z,m),jacE(D,Z,n))
        if err<1e-29:break
    assert err<1e-22,err
    return X+Z
if __name__=='__main__':
    ctx.prec=150
    constants()
    n,h,m,N=map(int,sys.argv[1:5]);ctx.cap=max(n,h)
    r,b=('.412','.3') if m in (0,1) else ('.340','.35')
    start=time.time()
    sol=center.run(n,h,float(r),float(b),32)
    co=np.fft.fft(np.vstack([sol,np.conj(sol[-2:0:-1])]),axis=0)/64
    sol=np.fft.ifft(np.vstack([co[:48],np.zeros((N-64,co.shape[1])),co[48:]]),axis=0)[:N//2+1]*N
    vals=[]
    for i,X in enumerate(sol):
        z=A(2*i/N).exp_pi_i()
        a=-B(r)*z/(1+B(b)*(1-z))
        data=sample(X,a,n,h,m)
        vals.append(data)
        if i%20==0: print('sample',i,'sec',round(time.time()-start,2),'e',data[-2],flush=True)
    F=[]
    for v in zip(*vals):
        q=A.dft(list(v)+[x.conjugate() for x in v[-2:0:-1]])
        F.append([(x.real/N).mid() for x in q])
    for i in range(0,N,20):
        print('DFT',i,max(float(abs(f[j])) for f in F for j in range(i,min(N,i+20))))
    name='data%d.txt'%m
    with open(name,'w') as file:
        print(n,h,m,N,r,b,file=file)
        for v in F:print(' '.join(x.str(33,radius=False) for x in v[:N//2]),file=file)
