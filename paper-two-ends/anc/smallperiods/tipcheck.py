"""Residues on the small parameter circle and critical-point scalar test."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from refinetip import *
def run(n,L):
    ctx.prec=200;ctx.cap=L;settings();start=time.time()
    rows=read('tip-series.txt');base=read('base-tip.txt')[0]
    assert len(rows)==8 and len(base)==5*n+3 and all(len(row)==len(base) for row in rows)
    print('last D',abs(base[2*n-1]))
    for j,y in enumerate(rows):
        print('degree',j,'offset mass',sum(abs(v-(base[i] if j==0 else 0)) for i,v in enumerate(y)).str(9),flush=True)
    # The leading derivatives concern the rescaled unit variable.
    t=T([y[-2] for y in rows]);rho=T([y[-1] for y in rows]);s=t/rho
    print('s0',s[0],'radius',abs(s[0])/16)
    print('s1,s2,residual slope',s[1],s[2],sum(i*abs(s[i]) for i in range(3,16)))
    print('t,rho variation',sum(abs(t[j]) for j in range(1,8)),sum(abs(rho[j]) for j in range(1,8)))
    maxv=B(0)
    for j in range(8):
        z=A(B(2)*j/8).exp_pi_i()
        a=bt.a0+B('1e-11')*z
        X=unpack([P(list(vals))(z) for vals in zip(*rows)],n)
        F,Y=system(a,X,True)
        u=Y[0]
        rad=B('1.06')
        print('node',j,'sec',round(time.time()-start,2),'mass at 1.06',*[sm(g,rad).str(5) for g in X[:5]],'arg',max(sm(t0,rad) for t0 in u).str(6),'residual',magn(F).str(8),flush=True)
        assert max(sm(t0,rad) for t0 in u)<1
        maxv=maxv.max(magn(F))
    print('max and remainder',maxv,100*rad**(-L))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
