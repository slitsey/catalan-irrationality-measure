"""Appendix A.6 (Lemma 12.3(i)): directed disk comparisons along the odd
critical radii (producer).

Outward-rounded ball arithmetic (python-flint arb/acb, 160 bits), Lanford's
table through degree 24 (error below 7e-13 on |t| <= 1.8) and the rounded
center disks of Appendix A.4 (certified by centers.py; copied here).
Checks the invariance of the disk D_0 = {|w - .12| < .1}, the real-segment
bounds |p(1.69)| < 1.21 and .6 < |p(.24)| < .65, and, along each odd radius
j = 3, 5, ..., 19 (500 covering disks of ratio .95 and relative radius .1,
plus the endpoint) and along the limiting tube (150 disks), that every disk
reaches D_0 with all intermediate disks of modulus below 1.7 at each step
and below 1.69 overall.  Prints the largest number of steps for each radius
and the largest disk modulus met.  Stops with an AssertionError or
ArithmeticError on failure.

Run:  python rays.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import acb, arb, ctx
C, R = acb, arb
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


largest_modulus = [arb(0)]


def check_disk(z, r):
    for k in range(26):
        assert abs(z) + r < arb('1.7')
        largest_modulus[0] = largest_modulus[0].max(abs(z) + r)
        if abs(z - arb('.12')) + r < arb('.1'):
            return k
        y, dy = pd(z)
        assert abs(y) < 4.3 and abs(dy) < 2.3
        r = (abs(2*Q*y*dy) + arb('2e-5') + arb('2.5')*r)*r + arb('1e-11')
        z = Q*y*y
    raise ArithmeticError('disk did not reach the inner chart')


# w=Q t. At |w-.12| <= .1 use the disk about .12 and a derivative
# majorant computed on |w| <= .22.
Y = arb('.12')
c = arb('.22')
d = sum(j*abs(a)*c**(j-1) for j, a in enumerate(p) if j) + arb('7e-12')
f = abs(pd(acb(Y))[0]) + arb('7e-13')
assert abs(Q*pd(acb(Y))[0]**2-Y) + arb('1e-11') + q2*d*arb('.1')*(2*f+d*arb('.1')) < arb('.1')
assert abs(pd(acb('1.69'))[0]) + arb('7e-13') < arb('1.21')
assert abs(pd(acb('.24'))[0]) - arb('7e-13') > arb('.6')
assert abs(pd(acb('.24'))[0]) + arb('7e-13') < arb('.65')

for j in [*range(3, 20, 2), 41]:
    z = centers[j-1]
    count = 150 if j == 41 else 500
    d = arb(1)
    maximum = 0
    for i in range(count):
        maximum = max(maximum, check_disk(z*(1-d), arb('.1')*abs(z)*d+arb('3e-11')))
        d = d*arb('.95')
    if j == 41:
        assert d < arb('.0005')
    else:
        maximum = max(maximum, check_disk(z, arb('1.1')*abs(z)*d+arb('3e-11')))
    print(j if j != 41 else 'limit', count, maximum)
assert largest_modulus[0] < arb('1.69')
print("largest disk modulus met:", largest_modulus[0].str(6))
print("PASS: odd radial continuation and the limiting tube")
