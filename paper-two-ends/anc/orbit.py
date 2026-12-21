"""Generate trial inverse points for the integer checks in stokes.py.
Running it overwrites inverse-orbit.json; use a scratch copy."""
from pathlib import Path
import sys,os,json
sys.path.insert(0,os.getcwd())
from stokes import mp, prep, read, val, rd
def calc():
    q,c,s,k,g,*_=prep(read())
    gf=lambda p,z:mp.polyval([val(v) for v in p.coeffs()[::-1]],z-mp.mpf('.5'))
    gp=g.derivative()
    z=mp.mpc('.5','-.99')
    a=val(q)*z
    w=gf(s,z); xi=mp.exp(-2j*mp.pi*w)
    chain=[a];prod=[mp.mpf(1)]
    hints=[1.21+.33j,-.1-.12j,.83+.78j,-.04-.34j,.51+.64j,.11-.38j,.42+.5j,.20-.36j]
    for j in range(202):
        x=hints[j] if j<len(hints) else chain[-2]
        for _ in range(14):
            r=(gf(g,x)-a)/gf(gp,x)
            x=x-r
            if abs(r)<mp.mpf('1e-70'):break
        assert abs(gf(g,x)-a)<mp.mpf('1e-70')
        a=x;chain.append(a)
        prod.append(prod[-1]/gf(gp,a))
    print('xi',complex(xi))
    for i in [20,40,60,100,160,200]:
        h=chain[i+2]-chain[i]
        l=chain[i-2]-chain[i]
        # polynomial interpolating time derivative from -1,0,1
        psi=-(l*l+h*h)/(h*l*(l-h))
        r=val(q)*psi*prod[i]/gf(s.derivative(),z)
        print(i,'h,l,y',complex(h),complex(l),float(abs(chain[i].imag)),'d',complex(psi),'ratio',complex(r),'a2',complex((r-1)/xi/r))
    Path('inverse-orbit.json').write_text(json.dumps([[int(rd(x.real)),int(rd(x.imag))] for x in chain],indent=0))
if __name__=='__main__':calc()
