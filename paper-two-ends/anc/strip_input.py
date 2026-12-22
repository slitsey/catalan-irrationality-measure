"""Integer polynomial inequalities for the marked input of Appendix F (repelling mode). No third-party modules."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import json
assert __debug__
base=Path(__file__).resolve().parent
B=384
M=1<<B
def z(s):return int(Q(s)*M)
def fl(t):return t/M
def read(path):return json.loads((base/path).read_text())
q,c,*s=read('jets.json')['base']
lam,*w=map(z,read("vector.json"))
V,U=[list(map(z,row)) for row in read("testpolys.json")]
def odd(x):return sum(x**k/k for k in range(1,320,2))
def log32(y):return 10*odd(Q(1,3))+2*odd((y-32)/(y+32))
ell=z(2*log32(Q(lam,M)))
L=z(log32(Q(M,q)))
def sc(a,b):return a*b//M
def div(a,b):return a*M//b
def norm(x):return sum(map(abs,x))
def const(t):return [t]+[0]*n
def pad(x):return x[:n+1]+[0]*max(0,n+1-len(x))
def drop(x,i):return pad(x[i:])
def diff(x):return pad([j*v for j,v in enumerate(x) if j])
def scale(x,t):return [sc(a,t) for a in x]
def add(x,y):return [a+b for a,b in zip(x,y)]
def sub(x,y):return [a-b for a,b in zip(x,y)]
def plus(x,t):return [x[0]+t]+x[1:]
def reset(k):
    global n,one,tail,invdef,peak
    n=k
    one=const(M)
    tail=invdef=peak=0
def mul(x,y):
    global tail
    r=[0]*(len(x)+len(y)-1)
    A=[(j,b) for j,b in enumerate(y) if b]
    for i,a in enumerate(x):
        if a:
            for j,b in A:r[i+j]+=a*b
    tail=max(tail,(norm(r[n+1:])+M-1)//M)
    return pad([t//M for t in r[:n+1]])
def comp(x,y):
    global peak
    t=const(0)
    for a in reversed(x):
        t=plus(mul(t,y),a)
        peak=max(peak,norm(t))
    return t
def inv(x):
    global invdef
    r=[div(M,x[0])]
    for i in range(1,n+1):
        r.append(-sum(x[k]*r[i-k] for k in range(1,i+1))//x[0])
    invdef=max(invdef,norm(sub(one,mul(r,x))))
    return r
def wt(f,r):
    return [x*r**i//M**i for i,x in enumerate(f)]
def exp0(x):
    # formal exponential, x[0]=0
    assert not x[0]
    y=[M]
    for k in range(1,n+1):
        y.append(sum(i*x[i]*y[k-i] for i in range(1,k+1))//(M*k))
    return y
def at(f,x):
    v=0
    for a in reversed(f):v=a+sc(v,x)
    return v
reset(110)
f=scale(s,-2*L)
g=exp0(pad([0]+f[1:]))
g=scale(g,div(M,at(g,-M//2)))
gp=diff(g)
h=norm(sub(gp,mul(g,diff(pad(f)))))
print('return',fl(h),fl(tail),fl(abs(at(g,-M//2)-M)),fl(norm(g)),fl(norm(gp)))
assert h+tail+abs(at(g,-M//2)-M)<z('1e-78')
assert norm(g)<3*M and norm(gp)<6*M and norm(diff(gp))<21*M
assert norm(w)<z('1.01') and norm(diff(w))<z('.002') and abs(at(w,-M//2)-M)<z('1e-48')
assert z('29.5763032000988108519')<lam<z('29.576303200098810852')
print('spectral',fl(ell),fl(L))
def testK():
    reset(55)
    x=pad([q//2-M//2,q])
    p=one
    A=const(0)
    for j in range(22):
        A=add(A,scale(mul(p,comp(w,x)),div(M**j,lam**j)))
        v=inv(comp(gp,x))
        p=mul(p,v)
        x=plus(comp(g,x),-M//2)
        print(j+1,*(fl(t) for t in [norm(x),norm(v),norm(p),tail,invdef]))
        assert norm(x)<z('.539') and norm(v)<6*M and norm(p)<21*M
        assert j>0 or norm(p)<M//2
        assert j!=1 or norm(p)<z('2.2')
    assert tail<z('1e-59') and invdef<z('1e-108') and peak<4*M
    assert norm(sub(A,scale(pad(w),sc(q,lam))))<z('1e-36')
    print('residual',fl(norm(sub(A,scale(pad(w),sc(q,lam))))),'peak',fl(peak),flush=True)
assert norm(wt(s,z('.55')))<z('.42') and 2*s[1]-norm(wt(diff(s),z('.55')))>z('.30')
assert z('3.39976')<L<z('3.39977') and z('6.77394')<ell<z('6.77395')
if __name__=='__main__':
    testK()
    print("PASS induced spectral polynomial")
