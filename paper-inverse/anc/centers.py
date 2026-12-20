"""Appendix A.4 and Theorem 13: finite inequalities from the center disks
(producer).

Outward-rounded ball arithmetic (python-flint arb/acb, 160 bits), using
Lanford's table through degree 24 with total error below 7e-13 on |t| <= 1.8.
Checks, in order: the rounded centers of levels 1 to 40 and of the limit
(residuals below 1e-13, derivative moduli, table moduli); the multiplier
|T'(beta)|^2 in (3.8717, 3.8719); the phase and cubic bounds (N3); the
period facts (third angle within 8.3e-12 of 43903/110628 times pi, fourth
angle); the separation table and the scaled logarithms at levels 19, 20;
the angular ratio rectangles (N5) for levels 16 to 24 with the integer test
for m <= 200; the 39 Stern-Brocot tests (every angle -theta_j/pi, 3 <= j <= 40,
and the limit, has no rational value of denominator at most 1e5); and the
log-concavity margins (moduli > .4 for N <= 5, ratio 1.05 for 6 <= N <= 20,
ratio 1.03 for the tail triples).  Stops with an AssertionError on failure.

Run:  python centers.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import acb as C, arb as R, ctx
ctx.prec=160

# Lanford Table 1, through row 24. Tail and rounding checked below.
p=list(map(R,"""1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8
-2.77305116e-10 -3.02842702e-10 2.67058928e-11 9.96229164e-13
-3.62420298e-13 2.17965774e-14 1.52923289e-15 -3.18472878e-16
1.13467210e-17 1.88167605e-18 -2.27561256e-19 -9.82244762e-22
2.06412975e-21 -1.24932005e-22 -1.07706120e-23""".split()))
assert len(p)==25
assert (sum(abs(p[j])*R('1.8')**j*R('1e-7') for j in range(10,25))+
        sum(R('2e-24')*R('1.8')**j for j in range(25,41))+R('5.51e-13'))<R('7e-13')
def pd(z):
    v=d=C(0)
    for c in reversed(p): d,v=d*z+v,z*v+c
    return v,d
q=sum(p)
Q=q*q
# Rounded Newton trial points in the scaled plane, in units of 10^-14.
raw=[
    (69283521707339,0),
    (-68321842108057,0),
    (47896955197994,-142598281635614),
    (-94286722050437,-106193761212432),
    (-29598549478180,-163431008227590),
    (-72848245305218,-144744397436872),
    (-53196836219045,-159398662532390),
    (-64541178999903,-153845029924914),
    (-59280715587446,-157578689139899),
    (-62216239904532,-156095406157034),
    (-60845592705955,-157055566886149),
    (-61604036167463,-156669206675858),
    (-61249234037301,-156916905677508),
    (-61445139689128,-156816899485869),
    (-61353448868442,-156880855431015),
    (-61404048260711,-156855011393081),
    (-61380362890538,-156871528587422),
    (-61393431739420,-156864852636533),
    (-61387314060416,-156869118600921),
    (-61390689479972,-156867394275450),
    (-61389109393514,-156868496080576),
    (-61389981195338,-156868050718425),
    (-61389573090421,-156868335291666),
    (-61389798258943,-156868220263484),
    (-61389692853756,-156868293762881),
    (-61389751010162,-156868264053445),
    (-61389723786163,-156868283036828),
    (-61389738806768,-156868275363489),
    (-61389731775367,-156868280266507),
    (-61389735654881,-156868278284641),
    (-61389733838815,-156868279550990),
    (-61389734840814,-156868279039115),
    (-61389734371761,-156868279366187),
    (-61389734630557,-156868279233980),
    (-61389734509410,-156868279318456),
    (-61389734576252,-156868279284310),
    (-61389734544962,-156868279306128),
    (-61389734562226,-156868279297309),
    (-61389734554144,-156868279302944),
    (-61389734558603,-156868279300666),
    (-61389734557342,-156868279301835),
]
centers = [C(x,y)/10**14 for x,y in raw]

def ball(r):
    return R(0,r)
def box(r):
    return C(ball(r),ball(r))
def f(z):
    return pd(z)[0]+box("7e-13")
q2=Q+ball("6e-13")
prev=None
radii=[R(s) for s in ("1e-12","1e-11")]+[R("2e-11")]*(len(centers)-2)
for i,(z,r) in enumerate(zip(centers,radii),1):
    assert abs(z)+r<R("1.69")
    v,d=pd(z)
    if i==1:
        assert abs(v)<R("1e-13") and abs(d)>R("1.2")
    else:
        prev=z if i==len(centers) else centers[i-2]
        assert abs(Q*v*v-prev.conjugate())<R("1e-13")
        assert abs(v)<(R('2.2') if i<=3 else R('3.3'))
        assert abs(2*Q*v*d)>(R('1.03') if i<=3 else R('1.7'))
    if i<=19 or i==len(centers):
        w=z+box(r)
        y=f(w*q2)**2
        assert abs(y)<R('1.62') and abs(f(q2*y)**2-R('.5'))<R('.6')
def der(z):
    v,d=pd(z)
    return 2*q2*(v+box('7e-13'))*(d+box('7e-12'))
beta=centers[-1]
kap=abs(der(beta+box('2e-11')))**2
assert kap>R('3.8717') and kap<R('3.8719')
phase=C(1)
def second(z):
    v=C(0)
    for j in range(len(p)-1,1,-1):
        v=v*z+j*(j-1)*p[j]
    return v+box('1.4e-10')
w=centers[0]+box('1e-12')
cubic=second(w)/(pd(w)[1]+box('7e-12'))
for i in range(2,21):
    w=centers[i-1]+box('2e-11')
    t=der(w)
    assert 1<abs(t)<3
    phase=phase.conjugate()*t**2
    f2=2*q2*((pd(w)[1]+box('7e-12'))**2+f(w)*second(w))
    cubic=f2/t+t*cubic.conjugate()
    if i>=3:
        y=phase*w**2
        assert abs(y.imag)>R('.64')*abs(y)
        assert abs((w*cubic).imag)>R('1.5')
    if i>=19:
        assert abs(cubic)>10**4 and abs((w*cubic).imag)>R('.3')*abs(w*cubic)
def arg(j):
    return centers[j-1].arg()+ball(radii[j-1]/(abs(centers[j-1])-radii[j-1]))
assert abs(-arg(3)/R.pi()-R(43903)/110628)<R('8.3e-12')
def dist(x):
    return abs(x-(x+R('.5')).floor())
for k in range(1,10):
    assert dist(110628*k*arg(4)/R.pi())>R('.001')
s=[None]
for j,(z,r) in enumerate(zip(centers[:-1],radii),1):
    err=R('3e-11' if j<=4 else '2.5e-11')
    assert r/(abs(z)-r)+radii[-1]/(abs(beta)-radii[-1])<err
    s.append((z/beta).log()+box(err))
def sigma(i):
    return abs(s[i].imag-s[i-1].imag)
for j in range(2,20):
    for i in range(1,j):
        gap=abs(s[i].real-s[j].real)
        if j<=15:
            assert gap>R('.000021')
        else:
            assert gap>R('.02')*sigma(j)
    if j>=16:
        assert sigma(j)<sigma(j-1)
for j in range(1,19):
    assert -s[j].real>R('2.30e-6')
    if j!=17:
        assert -s[j].real>R('8.8e-6')
assert -s[17].real<R('2.32e-6')
for i,x,y,r in [(19,'-.597','15.197','.003'),(20,'-2.827','-7.194','.002')]:
    assert abs(s[i]*10**6-C(x,y))+R('3.5')*abs(s[i])**2*10**6<R(r)
windows=[('1.9224','1.9229','3.87146','3.87208'),
         ('2.01358','2.01394','3.87147','3.87206')]
for i in range(16,25):
    a,b,c,d=map(R,windows[i%2])
    # Repeat at every two-step translate of the last two rows.
    def ang(j):
        return s[j].imag+(ball(R('3.5')*abs(s[j])**2) if i>=23 else 0)
    def sig(j):
        return abs(ang(j)-ang(j-1))
    u,v=sig(i-1)/sig(i),sig(i-2)/sig(i)
    print(i,u.mid().str(8),v.mid().str(8),'errors below',u.rad().str(3),v.rad().str(3))
    assert a<u<b and c<v<d
for window in windows:
    a,b,c,d=[int(k.replace('.','').ljust(6,'0')) for k in window]
    for m in range(1,201):
        assert (m*a+99999)//100000>m*b//100000 or (m*c+99999)//100000>m*d//100000
print('PASS: simultaneous real powers, phase, spacing and angular ratios')

# Consecutive Farey fractions about each angle, including the entire tail.
def no_short_period(angle):
    a,b,c,d=0,1,1,1
    while b+d<=100000:
        if (b+d)*angle>a+c:
            a,b=a+c,b+d
        else:
            assert (b+d)*angle<a+c
            c,d=a+c,b+d
    assert b*c-a*d==1 and a<b*angle and d*angle<c
for j in range(3,41):
    no_short_period(-arg(j)/R.pi())
assert R('15.21e-6')*R('.259')**11<R('6e-12')
no_short_period(-(arg(len(centers))+ball('6e-12'))/R.pi())
print('PASS: no angle denominator through 100000')

# The product with the first (positive) root omitted.
def product(a,b):
    q=[R(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            q[i+j]+=x*y
    return q
def check_concave(p,margin):
    assert all(x>0 for x in p)
    assert all(y*y>margin*x*z for x,y,z in zip(p,p[1:],p[2:]))
G=[-centers[1].real+ball(radii[1]),R(1)]
for i in range(3,21):
    z=centers[i-1]+box(radii[i-1])
    G=product(G,[abs(z)**2,-2*z.real,R(1)])
    if i<6:
        full=product(G,[-centers[0].real+ball(radii[0]),R(1)])
        assert all(abs(c)>R('.4') for c in full)
    else:
        check_concave(G,R('1.05'))
block=[R(1)]
for _ in range(3):
    z=beta+box('.00005')
    block=product(block,[abs(z)**2,-2*z.real,R(1)])
check_concave(block,R('1.03'))
print('PASS: prefix coefficient and triple convolution comparisons')
