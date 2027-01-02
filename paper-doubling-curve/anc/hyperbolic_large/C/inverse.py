"""Whole-interval inverse test for the finite clock map. Independent of spectral phases."""
import sys,time,json,hashlib
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import clock_check as cc
from clock_check import nd,mat,eye,require,mag,a,grid,ctx
from pencil import pol,ri,Z0
basisweights=cc.weights()
rangewt=[a(1)]*2+basisweights[2:]
fac=[750,1030,1130,830,670,280,95,46,24]
K=116
H=24
M=120
def divisor(ip):return a(fac[ip])/1000000
def jac(ip,t):
    b,Y=nd.trialpt(ip,t)
    N,l,r=grid[ip][2:]
    q,c,*u=Y
    T=2*q.log();lam=(-b).exp()
    w=pol((nd.to_pow*nd.col(u)).entries())
    Z=c-a('.5')
    g=lambda z:(T*w(z)).exp()
    gc=g(Z);dg=T*gc*w.derivative()(Z)
    y=-a('.5')
    for i in range(2*N+2):
        if i==2*N:y0=y
        y=g(y)-(gc-c)-(dg+lam)*(y-Z)-a('.5')
    sigma=y-y0
    require(sigma>a('8e-6'))
    _,B=nd.steps(b,Y,(N,l,r),True,False,False)
    s=sigma/divisor(ip)
    rows=B.tolist()
    return mat(rows[:2]+(mat(rows[2:])*s).tolist())
def gnode(i,n):
    return (a(2*i+1)*a.pi()/(2*n)).cos()
def kernel(n,m):
    # n Chebyshev sample points, m interpolation roots
    cos=lambda i,k,d:(a((2*i+1)*k)*a.pi()/(2*d)).cos()
    L=mat([[cos(i,k,n) for k in range(m)] for i in range(n)])
    R=mat([[cos(i,k,m)*(2 if k else 1)/m for i in range(m)] for k in range(m)])
    return (L*R).tolist()
def pointnorm(P,domain,out):
    sums=(mat([out])*ri(P)).entries()
    return max((s/t).upper() for s,t in zip(sums,domain))
def pilot(ip,full=False):
    clock=time.monotonic()
    nd.init(K,320)
    I=eye(K+2);us={}
    maxnorm=Z0;maxerr=Z0
    for i in range(H):
        j=(M//H)*i+(M//H-1)//2
        D=jac(ip,gnode(j,M))
        A=D.mid().inv().mid()
        us[j]=A
        maxnorm=maxnorm.max(pointnorm(A,rangewt,basisweights))
        maxerr=maxerr.max(pointnorm(I-A*D,basisweights,basisweights))
    print('interpolating',ip,float(maxnorm),float(maxerr),round(time.monotonic()-clock,2),flush=True)
    W=kernel(M,H)
    for j in (range(M) if full else [0,M//4,M//2,M-1]):
        if j in us:continue
        A=mat(K+2,K+2)
        for c,Z in zip(W[j],us.values()):A+=Z*c
        D=jac(ip,gnode(j,M))
        maxnorm=maxnorm.max(pointnorm(A,rangewt,basisweights))
        maxerr=maxerr.max(pointnorm(I-A*D,basisweights,basisweights))
    print('matrix comparison',ip,float(maxnorm),float(maxerr),round(time.monotonic()-clock,2),flush=True)
    return maxnorm,maxerr
if __name__=='__main__' and sys.argv[1]=='pilot':
    for ip in map(int,sys.argv[2:]):pilot(ip)


def inputs(ip):
    payload=cc.extent_record(ip)
    payload['matrix']=dict(nodes=M,degree=H-1,scale=fac[ip],bits=320,
        checker=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    return payload
def outpath(ip):
    return root/('inverse-%d.json'%ip)
def allpanels():
    for ip in range(len(grid)):
        dat=json.loads(outpath(ip).read_text())
        require(dat['input']==inputs(ip))
        require(dat['maxnorm']<=1200 and dat['residual']=='0.00001')
        require(json.loads(cc.extended_path(ip).read_text())==cc.extent_record(ip))
        print('panel',ip,'norm below',dat['maxnorm'])
    print('CLOCK INVERSE AUDIT PASS',M*len(grid))
def runpanel(ip):
    src=inputs(ip)
    require(json.loads(cc.extended_path(ip).read_text())==cc.extent_record(ip),'domain')
    bound,res=pilot(ip,True)
    lim=next(i for i in range(10,1201,10) if bound<i)
    require(res<a('0.00001') and inputs(ip)==src)
    dst=outpath(ip);tmp=dst.with_suffix('.tmp')
    data=dict(input=src,maxnorm=lim,residual='0.00001')
    tmp.write_text(json.dumps(data,sort_keys=True),encoding='ascii')
    tmp.replace(dst)
    print('INVERSE PASS',ip,lim,flush=True)
if __name__=='__main__' and sys.argv[1]=='cover':
    if sys.argv[2]=='audit':allpanels()
    else:
        for ip in map(int,sys.argv[2:]):runpanel(ip)

