"""Residual and nonzero variation of a local spectral solution (proof of Proposition B.7)."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tipspec import *
def check(L):
    ctx.prec=255;ctx.cap=L;settings();start=time.time()
    rows=read('tip-series.txt');sr=read('spec-series.txt');base=read('base-spec.txt')[0]
    assert len(sr)==5 and len(base)==5*420+4 and all(len(row)==len(base) for row in sr)
    for j,y in enumerate(sr):
        print('degree',j,'offset mass',sum(abs(v-(base[i] if j==0 else 0)) for i,v in enumerate(y)).str(9),flush=True)
    print('e',*[v[-1].str(9) for v in sr],flush=True)
    for j in range(5):
        z=A(B(2)*j/5).exp_pi_i();a=bt.a0+B('1e-11')*z
        X=unpack([P(list(vals))(z) for vals in zip(*rows)],680)
        Z=unpack([P(list(vals))(z) for vals in zip(*sr)],420)
        rad=B('1.06')
        print('node',j,'mass shape',sum(sm(t,rad) for t in X[:5]).str(8),'input max',max(sm(t,rad) for t in inputs(a,X)[3]).str(8),'mass spec',sum(sm(t,rad) for t in Z[:5]).str(8),flush=True)
        G=spectral(a,X,Z)
        print('node',j,'sec',round(time.time()-start,2),'residual',magn(G).str(9),flush=True)
    print('tail',B('2e8')*B('1.06')**(-L))
if __name__=='__main__':check(int(sys.argv[1]))
