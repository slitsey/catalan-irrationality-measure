"""Additional scalar inequalities for the shared period-two chart."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from transfer import *
def run():
    data,r,b=load(0)
    x=Path('data0.txt').read_bytes().splitlines()
    y=Path('data1.txt').read_bytes().splitlines()
    assert x[1:112]==y[1:112]
    assert (r,b)==(load(1)[1],load(1)[2]) or x[0].split()[4:]==y[0].split()[4:]
    constants(0);outer(0)
    o=P([-sum(data[i][j]*2*i*alpha**(i-1)/R for i in range(1,40)) for j in range(256)])
    d=P(data[110]);e=P(data[221])
    z=P([0,1]);p=-r*z*d*o;q=1+b-b*z
    N=16384
    # Linear interpolation in the complex plane does not preserve a lower
    # bound. Interpolate the REAL squared modulus (Laurent coefficients).
    def sq(f):
        c=f.coeffs()
        return f*P([v.conjugate() for v in reversed(c)])*z**(520-len(c)+1)
    def check(f):
        c=f.coeffs()
        a=A.dft(c+[0]*(N-len(c)))
        mn=min([(x*A(2*B(j)*520/N).exp_pi_i()).real.lower() for j,x in enumerate(a[:N//2+1])])
        err=5*sum((i-520)**2*abs(v) for i,v in enumerate(c))/N**2
        print('squared modulus difference, angular error',mn,err)
        return mn-err
    assert check(sq(e))>B('.30')**2
    assert check(sq(p)-B('.59714')**2*sq(q))>B('1e-9')
    der=p.derivative()*q+b*p
    h=B('.99')/200
    lo=min((der(h*(i+B('.5')+B(0,'.5001')))).real.lower() for i in range(200))
    print('derivative numerator',lo,'image at .99',p(B('.99'))/q(B('.99')))
    assert lo>B('.01') and (p(B('.99'))/q(B('.99'))).real>1
    print('PASS period two')
if __name__=='__main__':run()
