"""Join the analytic-domain, normalized residual, and inverse inputs, then check separation."""
import sys,json
from pathlib import Path
sys.dont_write_bytecode=True
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder))
import separation as sp
from separation import ic,grid
from pencil import a,ctx,require,col,mag,Z0
def wnorm(vec):return sum(mag(x)*t for x,t in zip(vec,ic.basisweights))
def change_windows():
    ic.nd.init(116,320)
    center=json.loads((ic.nd.paper/'anc/center.json').read_text())
    y=ic.nd.seed()
    # In this test use interval evaluation, without the midpoints used in trial suggestions.
    c=[a(q)/2**384 for q in center]
    p=ic.pol(c[2:])
    prev=c[:2]+(ic.nd.to_cheb*col([p(z) for z in ic.nd.pts])).entries()
    worst=a(0)
    for ip in range(len(grid)):
        low=ic.nd.trialpt(ip,a(-1))[1]
        er=wnorm([x-y for x,y in zip(low,prev)])
        worst=worst.max(er)
        require(er<a('1e-31'),'continuity')
        prev=ic.nd.trialpt(ip,a(1))[1]
    print('Window junction and limit PASS',float(worst))
def bounds(ip,maximum,basis=True):
    lo,hi,N,l,r=grid[ip];d=ic.divisor(ip)
    true_rem,lebesgue=sp.real_card(ip)
    s=(-a(lo)/500).exp()
    rho=s/(1-(1-s)/4)**2
    H=a('3.75')*sum(rho**i for i in range(N+r+1))
    p2=(a(2)*sum(i**4 for i in range(1,117))).sqrt()
    r0=a('1e-24') if ip<=3 else a('1e-23') if ip==4 else a('1e-22')
    r1=a('1e-24') if ip<3 else a('1e-23') if ip==3 else a('1e-22')
    t=a('2.8');weight=2*(1+1/t)/(1-1/t)**3
    C=23*H
    E=H*a('1.001')*(10*C**2+53*C+10**6)
    raw=((1+lebesgue)*E+2164*C+10000)
    hess=(p2*raw/d+10**7)*a('1.001')
    lin=4*weight*true_rem+p2*(lebesgue+1)*H*a('1e-45')/d+a('2e-45')
    error=2*a('1e-32')+p2*a('3.9')*a(sp.tight_target(ip))
    inv=a('1.25')*maximum
    z=max((inv*((error+lin)/h+hess*h)).upper() for h in (r0*a('.99'),r1*a('1.01')))
    print(ip,'H',float(H),'L',float(lebesgue),'res',float(error+lin),'quad',float(hess),'inverse',float(inv),'ratio',float(z))
    if basis:require(z<1,'separation')
def final():
    ic.allpanels()
    ic.cc.tb.audit_tubes()
    change_windows()
    for ip in range(len(grid)):
        receipt=json.loads((folder/('refined-%d.json'%ip)).read_text())
        require(receipt==dict(source=ic.cc.tb.receipt(ip),upper='3.9',node=sp.tight_target(ip)))
        data=json.loads(ic.outpath(ip).read_text())
        bounds(ip,data['maxnorm'])
    print('REAL CLOCK SEPARATION PASS')
if __name__=='__main__':
    if len(sys.argv)==1:final()
    else:
        change_windows()
        for ip in range(len(grid)):bounds(ip,int(sys.argv[1]),False)

