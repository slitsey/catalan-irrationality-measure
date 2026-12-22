"""Scalar inequalities after the two uniform validations."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import *
def check(m):
    data,r,b=load(m)
    ctx.cap=641
    degree=640
    go=[-sum(data[i][j]*2*i*alpha**(i-1)/R for i in range(1,40)) for j in range(256)]
    o=P(go);d=P(data[110]);e=P(data[221])
    assert abs(data[70][0]-B.pi()**2/8)<B('1e-8')
    z=P([0,1]);q=1+b-b*z
    p=(-r/4**m)*z*d*o**(m+1)
    Y=p.derivative()*q+b*p
    xfactor=(3*B.pi()**2/(128*16**m))*d*o**(2*m+2)
    x=xfactor*e
    c=B(['0','.999412211640','.999415277205'][m])
    lo=c-B('2e-11');hi=c+B('2e-11')
    J=c+B(0,'2.01e-11')
    print('m',m,'bracket',lo,hi)
    for a,sg in [(lo,1),(hi,-1)]:
        test=sg*(Y(a)/q(a)**2).real
        print('signed slope',test)
        assert test>B('2e-11')
    assert hi<B('.99942')
    assert abs(Y(J)/q(J)**2)<B('1e-8')
    mid=(p(c)/q(c)).real
    print('radius enclosure',(mid+B(0,'6e-15'))/16)
    print('X derivative at predictor',x.derivative()(J))
    print('factors',xfactor(J),xfactor.derivative()(J),e(J),e.derivative()(J))
    assert x.derivative()(J).real<B('-.66')
    assert abs(xfactor(J))<1 and abs(xfactor.derivative()(J))<4
    assert abs(e(J))<1 and abs(e.derivative()(J))<1
    for f in [-d,o]:
        assert sum(abs(f[i])*B('1.08')**i for i in range(1,f.length()))<abs(f[0])*B('.7')
    def lg(p):
        u=T(p.coeffs())
        return diff(u)/u
    a=lg(d)+(m+1)*lg(o)-lg(q)
    # Take coefficientwise positive parts including any intervals meeting 0.
    s=a[0].real+sum(a[j-1].real.max(B(0))*j for j in range(2,degree+1))
    u=1/B('1.08');k=degree+1
    remainder=10*u**k*(k*k/(1-u)+2*k*u/(1-u)**2+u*(1+u)/(1-u)**3)
    err=B('1e-15');w=B('.99942')
    pert=err*w*(1+w)/(1-w)**3
    print('log test',a[0].real,s,'tail',remainder,'perturbation',pert)
    assert s+remainder+pert<B('-.03')
    print('PASS',m)
if __name__=='__main__':
    for m in (1,2):check(m)
