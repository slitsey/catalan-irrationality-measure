"""Integer defect tests for the ordinary and mixed matching jets.
The four slots mean 1,u,v,uv with u^2=v^2=0. The uu slot is doubled.
"""
import sys, json, os
from pathlib import Path
here=Path(__file__).resolve().parent
anc=here
if os.environ.get('ANC_PYLIBS'): sys.path.insert(0,os.environ['ANC_PYLIBS'])
sys.path.insert(0,str(anc))
import stokes as st
from stokes import Z, ZP, D, n,h,xx,one,zero,rd,fl,val,mp,norm,log,scalar,evaluate,size
from math import comb, factorial
assert __debug__
cut=132
def load():
    return {k:(Z(a),Z(b),ZP(c)) for k,(a,b,*c) in json.loads((here/'jets.json').read_text()).items()}
def check(a,b):
    assert norm(a)*10**b<D,(size(a),b)
def times(x,y):return (x*y)//D
def nrm(x):return max(map(norm,x))
def scalar_poly_eval(p,x):
    return evaluate(p,x)
def point(g,x):
    t,a,b,c=x
    p,u,v,w=[evaluate(f,t) for f in g]
    dp,du,dv=[evaluate(f.derivative(),t) for f in g[:3]]
    dd=evaluate(g[0].derivative().derivative(),t)
    return p,u+times(dp,a),v+times(dp,b),w+times(dp,c)+times(du,b)+times(dv,a)+times(dd,times(a,b))
def polys(g,x,proof):
    # Shared powers for the eight ordinary polynomials that give this jet.
    f=list(g)+[v.derivative() for v in g[:3]]+[g[0].derivative().derivative()]
    t,a,b,c=x
    deg=max(v.degree() for v in f)
    power=[one,t]
    for j in range(2,deg+1):
        r=power[-1]*t
        if proof: assert norm(r.right_shift(cut+1))*10**82<D**2
        power.append(r.truncate(cut+1)//D)
    def at(v):
        return sum((p*k for p,k in zip(power,v.coeffs())),zero)//D
    p,u,v,w,dp,du,dv,dd=map(at,f)
    def product(x,y):
        r=x*y
        if proof: assert norm(r.right_shift(cut+1))*10**65<D**2
        return r.truncate(cut+1)//D
    z=(p,u+product(dp,a),v+product(dp,b),w+product(dp,c)+product(du,b)+product(dv,a)+product(dd,product(a,b)))
    return z,dp
def interpolation(vals):
    # Exact rational cardinal coefficients, a single dyadic truncation per entry.
    X=ZP([0,1]); P=X
    for j in range(1,h+1): P*=X*X-j*j
    result=[]
    for j in range(4):
        f=zero
        for i,y in enumerate(vals):
            k=i-h
            f+=(P//(X-k))*y[j]*((-1)**(h-k)*comb(2*h,i))
        result.append(f//factorial(2*h))
    return result
def mapjet(data,i,second=True):
    q,c,s=data['base'];qu,cu,su=data['u'];qv,cv,sv=data['uri'[i]]
    qw,cw,sw=data[['uu','ur','ui'][i]] if second else (Z(0),Z(0),zero)
    f=1 if i else 2
    qw*=f;cw*=f;sw*=f
    k=rd(2*mp.log(val(q)))
    ku=2*D*qu//q;kv=2*D*qv//q;kw=2*D*(qw*q-qu*qv)//(q*q)
    u=times(k,su)+times(ku,s)
    v=times(k,sv)+times(kv,s)
    w=times(k,sw)+times(ku,sv)+times(kv,su)+times(kw,s)
    base=st.expjet(times(s,k),110)
    g=[base,times(base,u),times(base,v),times(base,w+times(u,v))]
    a=c-D//2,cu,cv,cw
    mult=(D,k//2,0 if i else k//2,kv//2 if i else ku+times(k//2,k//2))
    J=[x-y for x,y in zip(point(g,a),(c,cu,cv,cw))]
    K=[x+y for x,y in zip(point([p.derivative() for p in g],a),mult)]
    g0=[p-j-times(xx-c,d) for p,j,d in zip(g,J,K)]
    g0[1]+=times(K[0],cu)
    g0[2]+=times(K[0],cv)
    g0[3]+=times(K[0],cw)+times(K[1],cv)+times(K[2],cu)
    w0=[s,su,sv,sw]
    if i:
        e1,e2=st.complex_exp(s)
        e=e1-one if i==1 else e2
        de=times(rd(2*mp.pi),e2 if i==1 else -e1)
        w0[2]-=e
        w0[3]-=times(de,su)
    return [q,qu,qv,qw],g,g0,J,K,w0
def rows(data,i,second=True):
    q,g,g0,J,K,w=mapjet(data,i,second)
    if second:
        assert data['base']==read_center()
        for key,(x,y,z) in data.items():
            assert abs(x)+abs(y)+norm(z)<(10 if key in ['base','u','i','r'] else 1000)*D
        assert norm(g[0].derivative()*D**2-g[0]*data['base'][2].derivative()*rd(2*mp.log(val(q[0]))))*10**70<D**3
        assert nrm(g0)<10**6*D and nrm(g)<10**6*D
        log('norms',i,'g',[size(x) for x in g],'J,K',*[list(map(fl,v)) for v in [J,K]])
    # Only substitution on .54 is used. Retain the extra terms of g before evaluation.
    for p in g0:
        if second: assert norm(p.right_shift(111))<10**6*D
    if second:
        for j,x in enumerate(g):
            assert norm(x.right_shift(111))*10**55<D
        assert norm(g[0].derivative()*D**2-g[0]*data['base'][2].derivative()*rd(2*mp.log(val(q[0]))))*10**80<D**3
        assert norm(g[0])<3*D and nrm(g[1:3])<50*D and norm(g[3])<600*D
        assert nrm([p.derivative() for p in g[1:3]])<1000*D
        for a0,mid in zip(q,[[33381060,521961442,521961442,-2120184074],[33381060,521961442,-86821115,1499428305],[33381060,521961442,-16462855,2316689790]][i]):
            assert abs(10**9*a0-mid*D)<2*D
    g0=[p.truncate(111) for p in g0]
    y=(-D//2,Z(0),Z(0),Z(0))
    nodes=[]
    t=[times(x,xx) for x in q];t[0]-=D//2
    for j in range(2*(n+h)):
        if second:
            assert abs(y[0])*100<54*D and max(abs(y[1]),abs(y[2]))<10**4*D and abs(y[3])<10**7*D
        y=point(g0,y);y=(y[0]-D//2,*y[1:])
        if (j+1)%2==0 and j+1>=2*(n-h):nodes.append(y)
        if j<2*n:
            if second:
                assert norm(t[0])*100<54*D and nrm(t[1:3])<10**4*D and norm(t[3])<10**7*D
            t,dp=polys(g0,t,second)
            t=(t[0]-D//2,*t[1:])
            if second:
                assert norm(dp)*10<24*D
                if j%2: assert norm(dp)*prev*1000<996*D**2
                prev=norm(dp)
    if second:
        assert max(abs(z[1]) for z in nodes)<100*D
        assert max(abs(z[3]) for z in nodes)<10**5*D
    P=interpolation(nodes)
    assert nrm(P)<10**10*D
    # Untruncated low-degree-in-parameter substitution. Truncate spatial powers at 140.
    def evalp(p):
        x=zero
        for a in reversed(p.coeffs()):
            y=x*w[0]
            if second:assert norm(y.right_shift(141))*10**77<D**2
            x=y.truncate(141)//D+a
        return x
    a,b,c,d=[evalp(p) for p in P]
    dp,du,dv=[evalp(p.derivative()) for p in P[:3]]
    dd=evalp(P[0].derivative().derivative())
    U,V,W=w[1:]
    Y=[a,b+times(dp,U),c+times(dp,V),d+times(du,V)+times(dv,U)+times(dp,W)+times(dd,times(U,V))]
    E=[p-y for p,y in zip(Y,t)]
    if second:
        log('defects before division',i,[size(x) for x in E])
        for j,p in enumerate(E):
            check(p,[69,65,40 if i else 65,37][j])
            check(J[j],85);check(K[j],85)
    return (J[3],K[3],E[3]) if i else (J[3]//2,K[3]//2,E[3]//2)
def read_center():
    a,b,*z=json.loads((anc/'center.json').read_text())
    return Z(a),Z(b),ZP(z)
if __name__=='__main__':
    x=load()
    for i in range(3):rows(x,i)
    log('PASS matching')
