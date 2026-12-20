"""Appendix A.1 (covering for Lemma 5.4, the reflection lemma): outward-rounded
disk check (producer).

Disk arithmetic with outward rounding (python-flint arb/acb, 112 bits): a
disk is a center and a radius; products, division by Q, square roots and
the local inverse h of f_* (Rouche comparison) are as stated in Appendix A.1.
Uses the degree-nine polynomial p of Section 2.2 with error 6e-7.  Checks
the fixed point beta of the reflected return in its disk of radius 3e-6,
the phase disks at the level-10 and level-11 centers, the two endpoints of
the tested segment, the 100-piece covering of the segment (each piece
enters the terminal disk in fewer than 16 steps), and, for every disk met
on the way and the terminal disk, that eight inverse steps, reflection by
either phase and eight forward steps end strictly inside the lower half of
|w| < 1.79.  Prints "reflection paths PASS" at the end.

Run:  python reflection.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import arb as R, acb as C, ctx
ctx.prec=112
p=[C(t)/10**9 for t in (10**9,-1527632997,104815195,26705671,-3527410,
                         81601,25285,-2556,-97,28)]
a=R(".39953528")
Q=R(".15962844")
eps=R(".0000006")
eq=R("6e-9")
def pd(z):
    f=d=C(0)
    for c in reversed(p):
        d,f=z*d+f,z*f+c
    return f,d
def mid(z):
    return C(z.real.mid(),z.imag.mid())
def disk(z,r=0):
    return mid(z),(R(r)+abs(z-mid(z))).upper()
def conj(t):
    z,r=t
    return z.conjugate(),r
def mul(t,s):
    z,r=t
    w,h=s
    return disk(z*w,abs(z)*h+abs(w)*r+r*h)
def divQ(t):
    z,r=t
    return disk(z/Q,(r+abs(z/Q)*eq)/(Q-eq))
def root(t):
    z,r=t
    assert abs(z)>r and (z.real>r or abs(z.imag)>r)
    return disk(z.sqrt(),r/(2*(abs(z)-r).sqrt()))
def h(t):
    y,e=t
    z=mid((y-1)/p[1])
    for _ in range(6):
        v,d=pd(z)
        z=mid(z-(v-y)/d)
    v,d=pd(z)
    delta=(abs(v-y)+e+eps).upper()
    r=(2*delta/(abs(d)+(abs(d)**2-4*R('.33')*delta).sqrt())*R('1.0001')).upper()
    assert abs(z)+r < R('1.8') and abs(d)*r > delta+R('.33')*r*r, (z,r,y,e)
    assert abs(z)+r < R('1.7') and (abs(y.imag)>e or y.real-e>-2 and y.real+e<5), (z,r,y,e)
    return z,r
def step(x):
    if abs(x[0])+x[1]<R("1.78"):
        try:
            return h(root(divQ(conj(x))))
        except AssertionError:
            pass
    z=root(conj(x))
    z=h(mul(z,disk(C(a),R('6e-9'))))
    z=divQ(h(root(z)))
    return divQ(h(root(z)))
def square(t):
    z,r=t
    return disk(z*z,r*(2*abs(z)+r))
def f(t):
    z,r=t
    assert abs(z)+r < R("1.8"),(z,r,abs(z)+r)
    v,d=pd(z)
    return disk(v,eps+r*(abs(d)+R(".33")*r))
def forward(t):
    return conj(mul(square(f(t)),qd))
def phi_near(t):
    z,r=t
    x=(abs(z-beta)+r+br)/R('1.56')
    assert x<1
    return disk(z-beta,r+br+R('1.56')*x*((1-x)**-2-1))
def phase(t):
    z,r=phi_near(t)
    return disk(z/z.conjugate(),2*r/(abs(z)-r))
qd=disk(C(Q),eq)
beta=mid(C('-.613897','-1.568683'))
br=R('3e-6')
bd=beta,br
P,D=pd(beta)
assert abs(2*Q*P*D)>R('1.95')
assert abs(Q*P*P-beta.conjugate())+R('1e-6')+R('2.5')*br**2 < R('.95')*br
x=disk(C('.69283522'),R('.000001'))
assert abs(pd(x[0])[0])+eps+R('.33')*x[1]**2 < abs(pd(x[0])[1])*x[1]
rays=[]
for i in range(2,12):
    if i==3:
        z,r=divQ(x)
        x=h((C(0,(-z.real).sqrt()),r/(2*(-z.real-r).sqrt())))
    else:
        x=h(root(divQ(conj(x))))
    if i in (10,11):rays.append(phase(x))
print("rays",rays)
for (z,r),c,bound in zip(rays,[C('.0671','-.9978'),C('.7882','-.6155')],['.031','.017']):
    assert abs(z-c)+r<R(bound)
def test(w):
    for _ in range(8):w=step(w)
    for ray in rays:
        z,r=mul(ray,conj(phi_near(w)))
        # Invert normalized schlicht map on the disk about beta.
        t=(abs(z)+r).upper()
        assert t<R('.04')
        s=(t*R('1.06')).upper()
        e=s*((1-s/R('1.56'))**-2-1)
        assert s>t+e
        u=disk(beta+z,r+br+e)
        for i in range(8):
            u=forward(u)
        assert abs(u[0])+u[1]<R("1.79") and u[0].imag+u[1]<0, (u,w)
def run():
    start=mul(qd,bd)
    end=step(start)
    print("endpoints",start,end)
    assert abs(start[0]-C('-.097995','-.250406'))+start[1]<R('2e-6')
    assert abs(end[0]-C('.138316','-.710127'))+end[1]<R('3e-6')
    n=100
    tail=R('.005')
    test(divQ((beta,tail+br)))
    for j in range(n):
        t=R(2*j+1)/(2*n)
        x=disk(start[0]+t*(end[0]-start[0]),
               max(start[1],end[1])+abs(end[0]-start[0])/(2*n))
        assert abs(x[0])+x[1]<R('1.7') and x[0].imag+x[1]<0
        assert f(x)[0].real>f(x)[1] and f(x)[0].imag>f(x)[1]
        assert abs(square(f(x))[0])+square(f(x))[1]<R('1.7')
        for k in range(16):
            if abs(x[0]-beta)+br+x[1]<tail:break
            test(divQ(x))
            x=step(x)
        else:raise AssertionError(x)
    print("reflection paths PASS")
if __name__=="__main__":run()
