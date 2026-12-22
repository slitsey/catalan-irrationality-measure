"""Projected equations in centered normalized disks. Numerical survey."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from probe import np,basis,mul,scale,der,shift,vec,start,pi
C=.45;R=1.10;S=.46
def times(f,Q):
    from numpy.lib.stride_tricks import sliding_window_view
    m=len(f)
    return sliding_window_view(np.pad(f,(m-1,0)),m)[:,::-1]@Q
def func(X,a,n,h,rep=False):
    d=len(X)
    g=X[:n]
    H=np.r_[-1.,S,X[n:n+h-2]]
    v=X[n+h-2:-1].copy()
    v[1:]*=a
    tau=X[-1]*a
    eye=np.eye(d,dtype=complex)
    dg=eye[:n]
    dH=np.vstack((np.zeros((2,d)),eye[n:n+h-2]))
    dv=eye[n+h-2:-1].copy()
    dv[1:]*=a
    dtau=a*eye[-1]
    j=np.arange(n)
    alpha=(1-C)/R
    o=-2*(j*alpha**(j-1))@g/R
    rho=1/o
    drho=2*rho**2*(j*alpha**(j-1))@dg/R
    args={}
    def compose(f,df,u,du,name):
        args[name]=u
        P=basis(u,len(f))
        return P@f,P@df+times(P[:,:-1]@der(f),du)
    def lift(U,label):
        u,du=U
        return compose(g,dg,(mul(u,u)-vec(len(u),0,C))/R,times(2*u/R,du),label)
    def inn(u,du,label):return compose(H,dH,u,du,label)
    Z=vec(h,1,1)
    Y,dY=lift(inn(rho*Z,np.outer(Z,drho),'small'),'hy')
    J,dJ=lift(lift(inn((rho**2/S)*v,(rho**2*dv+np.outer(2*rho*v,drho))/S,'hJ'),'J1'),'J2')
    L,dL=lift(inn((rho*tau/S)*v,(rho*tau*dv+np.outer(v,tau*drho+rho*dtau))/S,'hL'),'L1')
    Q,dQ=compose(g,dg,vec(n,0,(a*a-1)*C/R)+vec(n,1,a*a),dv*0,'q')
    E=J-a*g
    dE=dJ-a*dg
    E[1:]/=-a;dE[1:]/=-a
    F=L+Q
    dF=dL+dQ
    F[1:]/=a*a;dF[1:]/=a*a
    f=np.r_[E,(H-Y)[2:],F,1+alpha**j@g]
    B=np.vstack((dE,(dH-dY)[2:],dF,alpha**j@dg))
    if rep:return args,o,tau,g,H,v,B,f
    return f,B
def run(n,h,r,b,count,save=None):
    Y=start(n,h)
    Y[:n]=scale(shift(Y[:n],C,n),R)
    Y[n:-2]*=S**np.arange(2,h)
    X=np.r_[Y[:-2],pi*pi/8,-pi*R,np.zeros(n-2),-2/pi]
    def solve(X,a):
        for i in range(15):
            f,B=func(X,a,n,h)
            if max(abs(f))<2e-13:return X
            X=X-np.linalg.solve(B,f)
        raise ValueError((a,max(abs(f))))
    for a in np.linspace(-.1,-r,8):X=solve(X,a)
    sol=[];worst={}
    for i in range(count+1):
        z=np.exp(1j*pi*i/count)
        a=-r*z/(1+b*(1-z))
        X=solve(X,a)
        args,o,tau,g,H,v,B,f=func(X,a,n,h,True)
        sol.append(X.copy())
        w={k:sum(abs(y)) for k,y in args.items()}
        w.update({'A':np.linalg.norm(np.linalg.inv(B),1),'g':abs(g[-1]),'H':abs(H[-1]),'v':abs(v[-1]),'err':max(abs(f))})
        for k,y in w.items():
            if k not in worst or y>worst[k][0]:worst[k]=(float(y),i)
        if i in [0,1,count//4,count//2,count]:print(i,'omega',o,'s',o*tau,'measures',' '.join(k+'=%.5g'%y for k,y in w.items()),flush=True)
    print('maxima',worst,flush=True)
    if save:np.save(save,np.array(sol))
    return sol
if __name__=='__main__':
    if len(sys.argv)>4:C,R,S=map(float,sys.argv[4:7])
    run(int(sys.argv[1]),int(sys.argv[2]),.4117,.3,int(sys.argv[3]))
