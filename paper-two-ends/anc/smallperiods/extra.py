"""Second-radius checks on the finite derivative mesh and multiplier bounds."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import *
def extra(m):
    data,r,b=load(m)
    ctx.cap=96
    t0=time.time();v0=None
    for i,X in enumerate(samples(data,640,1)):
        z=A(-2*B(i)/640).exp_pi_i();a=-r*z/(1+b*(1-z))
        X=list(X)
        g,H,v,d,t,o,rho,u,inner,hd,p,V,F=chart(X,a,40,32)
        J=p[3]*p[1]*hd[1]*rho**2/S
        L=p[2]*hd[2]*rho/S
        D=B('1.6');E=B('1.83')
        w=[sm(x,E) for x in u[:3]]
        y=[sm(H,x) for x in w]
        y.append(sm(g,(y[1]**2+C)/R))
        w0=[sm(x,D) for x in u]
        for j in range(4):w0[j+3]=(sm(u[j+3],D)+(y[j]**2+C)/R*(D/E)**96).upper()
        y0=[sm(inner[j],D)+y[j]*(D/E)**96 for j in range(4)]
        gp=[2*y0[j]*sm(diff(g),w0[j+3])/R for j in range(4)]
        jd=gp[3]*gp[1]*sm(diff(H),w0[1])*abs(rho)**2/S
        ld=gp[2]*sm(diff(H),w0[2])*abs(rho)/S
        values=[sm(L-1),sm(J),sm(p[3]*p[1]),sm(p[2]),sm(p[3]),sm(d*L+B('.7')),abs(d+B('.7')),abs(X[-2]+B('.45')),abs(1/o),
                *w0,maxv(jd,ld),*gp,sm(v,D),sm(diff(H),w0[0])]
        v0=values if v0 is None else [maxv(x,y) for x,y in zip(values,v0)]
        if i%80==0: print('mesh',m,i,round(time.time()-t0,1),pretty(v0),flush=True)
    print('MAX',m,*[x.str(9) for x in v0],flush=True)
if __name__=='__main__':
    for m in [1,2]:extra(m)
