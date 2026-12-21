"""Exact integer tests for the constrained root, the two responses and the
horn coefficient in the proof of the large-order Stokes theorem.

Ancillary file of "The Feigenbaum fixed point at the ends of its parameters",
Appendix F, "The limiting return and the residue bounds".
Run from this directory with  python -B stokes.py  (assertions must be on). The arrays in center.json
and inverse-orbit.json contain integer numerators with denominator 2**384.
All pass/fail inequalities use integers. Decimal output is for orientation.
The optional 'new' mode re-creates center.json from earlier numerical jets,
which are not distributed; the supplied center.json is the tested witness.
The mode 'orbit' runs only the inverse-orbit tests.
"""
import sys
if not __debug__:
    raise RuntimeError("Use Python without -O so every inequality is checked.")
sys.dont_write_bytecode=True
import os
# python-flint and mpmath must be importable. If they are installed in a
# separate folder, put its path in the environment variable ANC_PYLIBS.
if os.environ.get('ANC_PYLIBS'): sys.path.insert(0,os.environ['ANC_PYLIBS'])
from flint import fmpz_poly as ZP, fmpz as Z, fmpz_mat
from mpmath import mp
from math import comb, factorial
import json, time
from pathlib import Path
root=Path(os.environ.get('JETS','.'))  # folder of earlier jets, 'new' mode only

mp.dps=110

b=384
D=Z(2)**b
n=256
h=48
K=84
M=64
start=time.time()
def log(*a): print(round(time.time()-start,2),*a,flush=True)
def rd(x): return Z(int(mp.nint(x*int(D))))
def val(x): return mp.mpf(int(x))/int(D)
def fl(x): return int(x)/int(D)
def norm(a): return sum(map(abs,a.coeffs()),Z(0)) if isinstance(a,ZP) else abs(a)
def size(a): return fl(norm(a))
def scalar(a,b): return a*b//D
def power(a,j):
    y=D
    for _ in range(j):y=scalar(y,a)
    return y
def evaluate(p,t):
    a=Z(0)
    for x in reversed(p.coeffs()):a=scalar(a,t)+x
    return a
def compose(p,t):
    a=ZP([])
    for x in reversed(p.coeffs()):a=mul(a,t)+x
    return a
def mon(a):return ZP([a])
one=mon(D)
xx=ZP([D//2,D])
zero=ZP([])
loss=Z(0)
track=False
def mul(x,y):
    global loss
    if isinstance(x,ZP) and isinstance(y,ZP):
        if not track:return x.mul_low(y,K+1)//D
        a=x*y
        if a.degree()>K:
            loss=max(loss,norm(a.right_shift(K+1))//D)
        return a.truncate(K+1)//D
    return x*y//D
def phase(tag):
    global loss
    if track:
        log(tag,'loss',fl(loss))
        assert loss*10**{'orbit':90,'lagrange':60,'adjoint':80,'forced':34}[tag]<D
    loss=Z(0)
def initial():
    dat=json.load(open(next(root.glob('G-jets-34*.json'))))
    q,c,*g=[mp.mpf(row[0]) for row in dat]
    g=[x*2**i for i,x in enumerate(g)]+[mp.mpf(0)]*(M+1-len(g))
    f=[mp.log(g[0])]
    for i in range(1,M+1):
        f.append((i*g[i]-sum(k*f[k]*g[i-k] for k in range(1,i)))/(i*g[0]))
    s=ZP([rd(x/(2*mp.log(q))) if i<=23 else Z(0) for i,x in enumerate(f)])
    return rd(q),rd(c),s

def expjet(p,d):
    t=[rd(mp.exp(val(p[0])))]
    co=p.coeffs()
    for i in range(1,d+1):
        t.append(sum(j*co[j]*t[i-j] for j in range(1,min(i,len(co)-1)+1))//(i*D))
    return ZP(t)

def lagrange(s):
    # Cardinal polynomials with factors of norm at most 1+1/j.
    E=[]
    for j in range(-h,h+1):
        a=one
        for l in range(1,h+1):
            for i in [l,-l]:
                if i!=j:a=a-mul(a,s)//i
        if j:
            a=mul(a,s)*((-1)**(abs(j)+1)*comb(2*h,j+h))//(j*comb(2*h,h))
        E.append(a)
    return E
def prep(X):
    q,c,s=X
    k=rd(2*mp.log(val(q)))
    f=mul(s,k)
    g=expjet(f,84)
    a=c-D//2
    J0=evaluate(g,a)-c
    J1=evaluate(g.derivative(),a)+D
    g0=g-J0-mul(xx-c,J1)
    return q,c,s,k,g,g0,J0,J1

savecols=[]
def system(X):
    """Normalized relative-time row and its differential, in column order q,c,s_j."""
    savecols.clear()
    q,c,s,k,g,g0,J0,J1=prep(X)
    a=c-D//2
    r=mul(xx,q)-D//2
    dp=g0.derivative()
    chain=[]; path=[]; y=-D//2
    for j in range(2*(n+h)+1):
        path.append(y)
        if j<2*n:
            v=compose(g0,r);d=compose(dp,r)
            chain.append((r,d))
            r=v-D//2
        y=evaluate(g0,y)-D//2
    phase('orbit')
    p=path[2*(n-h):2*(n+h)+1:2]
    ell=lagrange(s)
    P=sum((mul(t,u) for t,u in zip(ell,p)),zero)
    # derivative through the nodal differentiation matrix
    v=[]
    for i,y in enumerate(p):
        v.append(sum((-1)**abs(i-j)*comb(2*h,j)*(u-y)//(i-j) for j,u in enumerate(p) if j!=i)//comb(2*h,i))
    p1=sum((mul(t,u) for t,u in zip(ell,v)),zero)
    tau=v[h]
    E=P-r
    phase('lagrange')
    if track:
        assert 77*D < tau*10**6 < 78*D
        assert norm(p1-tau)*250 < tau
        assert norm(E)*10**65<D and (abs(J0)+abs(J1))*10**90<D
        assert sum(map(norm,ell))<5*D
        assert max(norm(t) for t,d in chain)*100<54*D
        assert max(norm(d) for t,d in chain)*10<24*D
        assert max(norm(chain[i][1])*norm(chain[i+1][1]) for i in range(0,len(chain),2))*1000<995*D**2
        assert all(abs(y)*100<54*D for y in path)
        assert all(abs(evaluate(dp,y))*10<24*D for y in path)
        assert max(abs(evaluate(dp,t)*evaluate(dp,u)) for t,u in zip(path[:-1:2],path[1::2]))*1000<996*D**2
        assert all(34*D<(y+D//2)*100<36*D for y in path[2*(n-h)::2])
        assert 3502*D<(path[2*n]+D//2)*10000<3503*D
        assert norm(r-path[2*n])*10000<D
        assert max(abs(t) for t in v)*100<D
        log('l1 gap, p1, error',size(p1-tau)/fl(tau),fl(tau),size(E),fl(J0),fl(J1))
        log('s,exp,orbit,L',size(s),size(g),max(size(t) for t,d in chain),sum(size(t) for t in ell))
        log('pair',max(size(chain[i][1])*size(chain[i+1][1]) for i in range(0,len(chain),2)),max(size(d) for t,d in chain))
        log('central',fl(path[2*n]+D//2),size(r-path[2*n]),'max coeff g',size(g.derivative()))
    # adjoints from P and B for the functional dP-dB, moments in y=x-1/2
    A=one
    w=zero
    coeff=[zero for _ in range(M+1)]
    cq=zero;cc=zero
    gc2=evaluate(dp.derivative(),a)
    C=zero;C1=zero
    for j in range(2*(n+h)-1,-1,-1):
        if (j+1)%2==0 and j+1>=2*(n-h): w=w+ell[(j+1)//2-(n-h)]
        y=path[j]
        C=C+w; C1=C1+mul(w,y-a)
        f0=evaluate(g,y)
        cq=cq+mul(w,scalar(f0,evaluate(s,y)))
        B=mul(w,scalar(f0,k))
        if j<2*n:
            t,d=chain[j]
            C=C-A; C1=C1-mul(A,t-a)
            az=mul(A,compose(g,t))
            cq=cq-mul(az,compose(s,t))
            L=mul(az,k)
        for i in range(M+1):
            coeff[i]=coeff[i]+B
            if j<2*n:
                coeff[i]=coeff[i]-L
                L=mul(L,t)
            B=mul(B,y)
        w=mul(w,evaluate(dp,y))
        if j<2*n:A=mul(A,d)
    phase('adjoint')
    fc=evaluate(g,a)
    fd=evaluate(g.derivative(),a)
    vs=evaluate(s,a)
    vd=evaluate(s.derivative(),a)
    r0=[2*fc*vs//q,fd-D]; r1=[2*(fd*vs+fc*vd)//q,gc2]
    cq=cq*(2*D)//q-mul(A,xx)
    cc=2*C-mul(C1,gc2)
    W=[cq,cc]
    for j in range(M+1):
        m=power(a,j)
        dm=power(a,j-1)*j if j else Z(0)
        r0.append(scalar(k,scalar(fc,m)))
        r1.append(scalar(k,scalar(fd,m)+scalar(fc,dm)))
        W.append(coeff[j]+p1.left_shift(j))
    columns=[]
    for i,(b0,b1,t) in enumerate(zip(r0,r1,W)):
        if i!=1:t=t-mul(C,b0)-mul(C1,b1)
        savecols.append(t.right_shift(M+1)*D//tau)
        columns.append([b0,b1]+[(t[j]*D)//tau for j in range(M+1)])
        if track and i>1 and i-2 in [0,1,2,3,9,25,45,M]:
            log('col',i-2,'compact',size(t-p1.left_shift(i-2))/fl(tau),'high',size(t.right_shift(M+1))/fl(tau))
    if track:
        assert max(map(norm,savecols))*1000<4*D
        assert max(sum(map(abs,v)) for v in columns)<100*D
        log('E hi',size(E.right_shift(M+1)), 'maxC',size(C),size(C1))
    return columns,[J0,J1]+[E[j]*D//tau for j in range(M+1)],p1,tau

def inverse_columns(cols):
    # Input and output are lists of columns. Invert the integer matrix
    # exactly over Q, then retain a dyadic approximate inverse.
    B = fmpz_mat(cols).inv()
    m = len(cols)
    return [[(D**2 * B[j,i].p) // B[j,i].q for i in range(m)] for j in range(m)]
def approx(X):
    J,R,p1,tau=system(X)
    ib = inverse_columns(J)
    v = [sum(col[i]*a for col,a in zip(ib,R))//D for i in range(M+3)]
    log('residual',sum(size(x) for x in R),'step',sum(size(x) for x in v))
    q,c,s=X
    return q-v[0],c-v[1],s-ZP(v[2:])
def save(X):
    q,c,s=X
    Path('center.json').write_text(json.dumps([int(q),int(c)]+list(map(int,s.coeffs()))))
def read():
    q,c,*s=map(Z,json.loads(Path('center.json').read_text()))
    return q,c,ZP(s)

def complex_exp(p):
    # Taylor coefficients of exp(-2 pi i s).
    y=mul(p,rd(-2*mp.pi))
    a=[rd(mp.cos(val(y[0])))]; b0=[rd(mp.sin(val(y[0])))]
    for i in range(1,K+1):
        a.append(-sum(j*y[j]*b0[i-j] for j in range(1,i+1))//(D*i))
        b0.append(sum(j*y[j]*a[i-j] for j in range(1,i+1))//(D*i))
    return ZP(a),ZP(b0)
def small(t,rad=D//2):
    return sum(abs(a)*rad**j//D**j for j,a in enumerate(t.coeffs()))
def stats(p):
    s=[]
    for i in range(4):
        s.append(fl(small(p)))
        p=p.derivative()
    return s

def arctan(u,alt):
    s=Z(0)
    for j in range(160):
        s+=(alt**j*u**(2*j+1))//((2*j+1)*D**(2*j))
    return s
def exponential(t):
    return sum(t**j//(factorial(j)*D**(j-1)) for j in range(1,180))+D
def check_constants(q,c,k,g,s,er,ei):
    u=(32*q-D)*D//(32*q+D)
    assert 0<u<D//10
    assert abs(k-4*(arctan(u,1)-5*arctan(D//3,1)))<10**8
    assert abs(g[0]-exponential(scalar(k,s[0])))<10**6
    pi=16*arctan(D//5,-1)-4*arctan(D//239,-1)
    assert abs(2*pi-rd(2*mp.pi))<10**7
    t=scalar(-2*pi,s[0])
    assert abs(t)<2*D
    for i,x in enumerate([er[0],ei[0]]):
        sm=sum((-1)**(j//2)*D*t**j//(factorial(j)*D**j) for j in range(i,180,2))
        assert abs(sm-x)<10**7
    assert 3338*D<q*100000<3339*D and 3911*D<c*10000<3912*D
    assert 6799*D< -k*1000<6800*D
    assert s.degree()==M and small(s)*1000<392*D
    assert abs(k*s[0])<2*D**2
    assert norm(s)*1000<644*D and norm(s.derivative())*1000<548*D
    assert s[0]*100>17*D and s[1]*1000>389*D and norm(s.right_shift(2))*100<8*D
    assert all(s[i]>0 for i in range(4))
    assert norm(g)<3*D and norm(g.derivative())<6*D and norm(g.derivative().derivative())<20*D
    f=mul(s,k); d=f.derivative();dd=d.derivative()
    assert small(d)*10<32*D and small(dd)*10<11*D and small(dd.derivative())*10<5*D
    assert -dd[0]>small(dd-dd[0])+D//2
    assert -evaluate(d,-D//2)*100>224*D and -evaluate(f,D//2)*1000<2665*D
    assert 69*D<evaluate(g,D//2)*1000<71*D
    assert small(g.derivative())*10<23*D
    assert -evaluate(g.derivative(),-D//2)*100>224*D
    assert norm(er)+norm(ei)<100*D
    # Pi squared / L to establish the displayed decimal rounding.
    assert 29030240959*(-k)*D + D**2//100 < 2*10**10*pi*pi < 29030240961*(-k)*D - D**2//100
    log('PASS elementary constants and real-branch bounds')

def cmul(a,b):
    x,y=a; u,v=b
    return (x*u-y*v,x*v+y*u)
def cdiv(a,b):
    x,y=b
    return tuple(t*D//(x*x+y*y) for t in cmul(a,(x,-y)))
def scale(a):return tuple(t//D for t in a)
def times(a,b):return scale(cmul(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def csum(a,b):return tuple(x+y for x,y in zip(a,b))
def mag2(a):return a[0]**2+a[1]**2
def ceval(p,t):
    a=(Z(0),Z(0))
    for v in reversed(p.coeffs()):a=csum((v,Z(0)),times(a,t))
    return a
def horn_check(q,s,g,er,ei):
    """Test the inverse points and the one interior value in the area inequality."""
    nodes=[tuple(map(Z,r)) for r in json.loads(Path('inverse-orbit.json').read_text())]
    assert len(nodes)==203
    v=(Z(0),-99*D//100)
    assert mag2(sub(nodes[0],(q//2,-99*q//100)))*10**180<D*D
    xi=csum(ceval(er,v),cmul((0,1),ceval(ei,v)))
    assert (92*D)**2<mag2(xi)*10**6<(94*D)**2
    der=ceval(s.derivative(),v)
    assert mag2(der)*100>9*D*D
    p=(Z(1),Z(0))
    for j,a in enumerate(nodes):
        u=sub(a,(D//2,Z(0)))
        assert mag2(u)*10000<(85*D)**2 and 3*D<(-1)**(j+1)*a[1]*100<78*D
        if j:
            r=sub(ceval(g,u),nodes[j-1])
            assert mag2(r)*10**110<D*D
            d=ceval(g.derivative(),u)
            assert mag2(d)*10**4>D*D
            if j<=200:p=cmul(p,d)
    # Remove the extra dyadic scale only at the end of the product.
    p=tuple(u>>(b*199) for u in p)
    assert D*D<mag2(p)<10**12*D*D
    a=nodes[200]
    y=-a[1]
    t=sub(nodes[202],a);l=sub(nodes[198],a)
    for u in [t,l]:
        assert (5*y)**2<mag2(u)*10**6<(6*y)**2
    assert mag2(sub(t,l))*10**4>y*y and y*1000>68*D
    psi=cdiv(csum(times(t,t),times(l,l)),times(times(t,l),sub(t,l)))
    r=cdiv(times((q,Z(0)),psi),times(p,der))
    log('ratio diagnostic',*[tuple(map(fl,v0)) for v0 in (t,l,p,der,psi,r)])
    assert mag2(sub(r,(10365*D//10000,-374*D//10000)))*10**8<D*D
    alpha=cdiv(sub(r,(D,Z(0))),times(r,xi))
    assert mag2(sub(alpha,(542*D//1000,-13*D//1000)))*10**6<D*D
    log('PASS inverse chain, disk point, quotient and area center')

def verify(X):
    q,c,s,k,g,g0,_,_=prep(X)
    cols,R,p1,tau=system(X)
    m=M+3
    ib=inverse_columns(cols)
    def defect(v,y):
        return sum(abs(sum(v[l]*cols[l][i] for l in range(m))-D*y[i]) for i in range(m))
    log('inverse norm',max(sum(size(x) for x in v) for v in ib),'defect',max(fl(defect(v,[D*int(i==j) for i in range(m)])//D) for j,v in enumerate(ib)))
    assert max(sum(map(abs,v)) for v in ib)<10*D
    assert max(defect(v,[D*int(i==j) for i in range(m)]) for j,v in enumerate(ib))*10**90<D**2
    er,ei=complex_exp(s)
    check_constants(q,c,k,g,s,er,ei)
    horn_check(q,s,g,er,ei)
    assert norm(g.derivative()-mul(g,mul(s.derivative(),k)))*10**65<D
    assert norm(er.derivative()-mul(ei,mul(s.derivative(),rd(2*mp.pi))))*10**48<D
    assert norm(ei.derivative()+mul(er,mul(s.derivative(),rd(2*mp.pi))))*10**48<D
    # Check the full differential defects including discarded powers.
    assert norm(g.derivative()*D**2-g*s.derivative()*k)*10**64<D**3
    for a0,a1 in [(er,ei),(ei,-er)]:
        assert norm(a0.derivative()*D**2-a1*s.derivative()*rd(2*mp.pi))*10**47<D**3
    log('exp defect', size(g.derivative()-mul(g,mul(s.derivative(),k))),size(er.derivative()-mul(ei,mul(s.derivative(),rd(2*mp.pi)))),size(ei.derivative()+mul(er,mul(s.derivative(),rd(2*mp.pi)))))
    log('g,s norms',stats(g),stats(s))
    for jpart,e in enumerate([er-one,ei]):
        y=mul(p1,e)*D//tau
        rhs=[Z(0),Z(0)]+[y[i] for i in range(M+1)]
        resp=[sum(v[l]*rhs[j] for j,v in enumerate(ib))//D for l in range(m)]
        dq,dc,*ds=resp
        ds=ZP(ds)
        err=defect(resp,rhs)//D
        high=y.right_shift(M+1)
        for a,t in zip(resp,savecols):high=high-mul(t,a)
        p=mul(ds,k)+s*(2*dq)//q
        dg=mul(g,p)
        assert err*10**75<D and norm(high)*10**31<D
        assert sum(map(abs,resp))<9*D
        if jpart==0:assert 867*D<-dq*10000<869*D
        else:assert 164*D<-dq*10000<166*D
        assert small(dg)*10<58*D and abs(evaluate(dg.derivative(),-D//2))<17*D
        log('dq,dc,norm',fl(dq),fl(dc),sum(size(v) for v in resp),'defect',fl(err),size(high))
        log('p',stats(p),'dg',stats(dg),'dg0prime',fl(evaluate(dg.derivative(),-D//2)))
        log('p coefs',[fl(p[i]) for i in range(12)])
        f=mul(s,k);d=f.derivative();r=d*p+D*p.derivative()
        # Before rescaling, r has denominator D**2. It represents p f' + p'.
        r=r//D
        rp=mul(r.derivative()-mul(r,d),d)-2*mul(r,d.derivative())
        gm=expjet(-f,140)
        assert norm(gm.derivative()*D**2+gm*s.derivative()*k)*10**55<D**3
        assert abs(gm[0]-exponential(-f[0]))<10**6
        assert small(mul(gm,rp))<(1800 if jpart==0 else 4300)*D
        log('r,rp,er,erp',fl(small(r)),fl(small(rp)),fl(small(mul(gm,r))),fl(small(mul(gm,rp))))
    phase('forced')
    Gc=ZP([g0[g0.degree()]])
    a=c-D//2
    for j in range(g0.degree()-1,-1,-1):Gc=(Gc*ZP([a,D]))//D+g0[j]
    log('center expansion', [fl(Gc[j]) for j in range(10)])
    inner=Gc-c
    sq=ZP([])
    for v in reversed(Gc.coeffs()):sq=(sq*inner).truncate(36)//D+v
    assert small(inner,D//4)*10 < 4*D and small(Gc,2*D//5)<2*D
    assert 1102*D< -sq[3]*1000<1103*D
    assert small(sq.right_shift(4),D//8)*100<73*D
    log('sq expansion', [fl(sq[j]) for j in range(12)])
    for r in [8,9,10]:
        log('r',r,'inner',fl(small(inner,D//r)), 'fourth+',fl(small(sq.right_shift(4),D//r)))

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1:] not in (['new'],['orbit']):
        raise SystemExit('Expected no arguments, new, or orbit.')
    if 'new' in sys.argv:
        X=initial()
        for it in range(3):
            X=approx(X)
            save(X)
    track=True
    X=read()
    if 'orbit' in sys.argv:
        q,c,s,k,g,g0,_,_=prep(X)
        horn_check(q,s,g,*complex_exp(s))
        sys.exit()
    verify(X)
    log('PASS all integer inequalities')
