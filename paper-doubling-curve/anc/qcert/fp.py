"""Numerical doubling fixed point E (signed root) at real order d and spectrum of
T v(x) = v(qx)/q + v(G(x))/G'(x) on [0,1]. Double precision exploration (not rigorous)."""
import numpy as np
from numpy.polynomial import chebyshev as C

def nodes(N):
    k=np.arange(N+1)
    return 0.5*(1+np.cos(np.pi*(2*k+1)/(2*(N+1))))   # in (0,1)
def ev(c,x):  # chebyshev series on [0,1]
    return C.chebval(2*np.asarray(x)-1,c)
def dev(c,x):
    return 2*C.chebval(2*np.asarray(x)-1,C.chebder(c))
def resid(c,d,xs):
    lam=-ev(c,1.0); q=lam**d
    inner=ev(c,q*xs)
    r=ev(c,np.abs(inner)**d)+lam*ev(c,xs)
    return np.concatenate([r,[ev(c,0.0)-1]])
def solve(d,c0,N=None,tol=1e-13,maxit=60,verbose=False):
    c=np.array(c0,float)
    if N is not None and N+1!=len(c):
        c=np.concatenate([c,np.zeros(N+1-len(c))]) if N+1>len(c) else c[:N+1]
    N=len(c)-1
    xs=nodes(N)[:-1]  # N points (drop the one nearest 0)
    for it in range(maxit):
        r=resid(c,d,xs)
        J=np.empty((N+1,N+1))
        for j in range(N+1):
            e=np.zeros(N+1); h=1e-7; e[j]=h
            J[:,j]=(resid(c+e,d,xs)-resid(c-e,d,xs))/(2*h)
        dc=np.linalg.solve(J,-r)
        c=c+dc
        if verbose: print(it,np.abs(r).max(),np.abs(dc).max())
        if np.abs(dc).max()<tol: break
    return c,np.abs(resid(c,d,xs)).max()
def data(c,d):
    lam=-ev(c,1.0); q=lam**d
    return lam,q
def Tmatrix(c,d,M):
    lam,q=data(c,d)
    xs=nodes(M)
    Gx=ev(c,q*xs)**d
    dG=d*ev(c,q*xs)**(d-1)*dev(c,q*xs)*q
    V=C.chebvander(2*xs-1,M)
    A=C.chebvander(2*q*xs-1,M)/q+C.chebvander(2*Gx-1,M)/dG[:,None]
    return np.linalg.solve(V,A)   # coefficients -> coefficients
def spectrum(c,d,M=40):
    w=np.linalg.eigvals(Tmatrix(c,d,M))
    return w[np.argsort(-np.abs(w))]
c2=[0]*5
# d=2 start from power series 1-1.52763 t+0.104815 t^2+0.0267057 t^3-0.00352741 t^4
p=np.polynomial.Polynomial([1,-1.52763,0.104815,0.0267057,-0.00352741])
def start2(N=24):
    xs=nodes(N)
    return C.chebfit(2*xs-1,p(xs),N)
if __name__=='__main__':
    c,r=solve(2.0,start2(),verbose=True)
    lam,q=data(c,2.0)
    print('d=2 lam',lam,'alpha',-1/lam,'q',q,'res',r)
    for M in (30,40,50):
        print(M,np.round(spectrum(c,2.0,M)[:12],8))
