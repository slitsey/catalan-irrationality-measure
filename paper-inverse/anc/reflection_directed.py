"""Appendix A.1: second independent reproduction of the reflection covering,
directed, in 256-bit ball arithmetic (python-flint arb/acb).

Disks are circular with exact dyadic centers.  Every center operation that
is not exact in dyadic arithmetic is recentered and its ball enclosure
error is added to the outward radius.  Uses Lanford's table through degree
24 with error 7e-13.  Prints: the number of test disks (997 including the
terminal disk), the number of phases (2), the largest number of steps for
a piece to enter the terminal disk, the largest certified output modulus
(paper: below 1.705006) and the largest upper bound for the output
imaginary part (paper: below -0.4752760).

Run:  python reflection_directed.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import acb, acb_poly, arb, ctx

ctx.prec = 224
# Lanford's table through degree 24, in ascending order.
TABLE = """
1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8 -2.77305116079901172437e-10
-3.02842702213056632983e-10 2.67058928074807555396e-11
9.96229164102848231059e-13 -3.62420298290415608455e-13
2.17965774482707047701e-14 1.52923289948096260560e-15
-3.184728789952775e-16 1.134672106211871e-17 1.881676056825439e-18
-2.275612564632121e-19 -9.822447629421762e-22 2.064129756004508e-21
-1.249320059243689e-22 -1.0770612046e-23
""".split()
P = acb_poly([acb(s) for s in TABLE])
ERROR = arb("7e-13")
q = arb(P(1).real, ERROR)
Q = q**2


def reflection():
    """Circular disks with exact dyadic centers and outward Arb radii."""
    ctx.prec = 256
    radius_beta = arb("3e-6")
    beta = acb("-.61389734557342","-1.56868279301835").mid()
    a = -q
    midpoint_Q = Q.mid()
    midpoint_a = a.mid()

    def disk(center,radius=0):
        point = acb(center).mid()
        return point,(arb(radius)+abs(acb(center)-point)).upper()

    def multiply(A,B):
        c,r = A
        d,s = B
        return disk(c*d,abs(c)*s+abs(d)*r+r*s)

    def invQ(A):
        c,r = A
        center = c/midpoint_Q
        return disk(center,(r+Q.rad()*abs(center))/Q.lower())

    def root(A, reflect=False):
        c,r = A
        if reflect:
            c = c.conjugate()
        assert abs(c)>r
        if c.imag==0 and c.real<0:
            # Analytic root around this disk, with positive imaginary value at its center.
            value = acb(0,(-c.real).sqrt())
        else:
            assert abs(c.imag)>r or c.real>0 or r==0
            value = c.sqrt()
        return disk(value,r/(2*(abs(c)-r).sqrt()))

    def table(A):
        c,r = A
        assert abs(c)+r<arb("1.8")
        return disk(P(c),ERROR+abs(P.derivative()(c))*r+arb(".33")*r**2)

    def inverse(A):
        y,e = A
        c = ((y-1)/P.derivative()(0)).mid()
        for _ in range(9):
            c = (c-(P(c)-y)/P.derivative()(c)).mid()
        slope = abs(P.derivative()(c)).lower()
        delta = (abs(P(c)-y)+e+ERROR).upper()
        if not slope**2>arb("1.32")*delta:
            raise ValueError("Rouche discriminant")
        r = (arb("1.001")*2*delta/(slope+(slope**2-arb("1.32")*delta).sqrt())).upper()
        if not abs(c)+r<arb("1.7"):
            raise ValueError("inverse disk outside comparison region")
        assert delta+arb(".33")*r**2<slope*r
        assert abs(y.imag)<=e or (abs(c.imag)>r and y.imag*c.imag<0)
        if y.imag==0:
            assert -1/a.upper()<y.real-e and y.real+e<1/a.upper()**2
        return disk(c,r)

    exact_a = disk(midpoint_a,a.rad())
    reciprocal_a = 1/a
    inv_a = disk(reciprocal_a.mid(),reciprocal_a.rad())
    exact_Q = disk(midpoint_Q,Q.rad())

    def J(A):
        w = root(A,reflect=True)
        if abs(A[0])+A[1]<arb("1.78"):
            try:
                return inverse(multiply(w,inv_a))
            except ValueError:
                pass
        first = inverse(multiply(w,exact_a))
        second = inverse(root(first))
        return invQ(inverse(root(invQ(second))))

    def Tbar(A):
        f = table(A)
        c,r = multiply(exact_Q,multiply(f,f))
        return c.conjugate(),r

    def displacement(A):
        c,r = A
        l = abs(c-beta)+r+radius_beta
        assert l<arb("1.56")
        return disk(c-beta,r+radius_beta+koenigs_error(l))

    def koenigs_error(l):
        return l*((1-l/arb("1.56"))**(-2)-1)

    c,r = Tbar(disk(beta))
    assert abs(c-beta)+r+radius_beta+arb("2.5")*radius_beta**2 < abs(2*Q*P(beta)*P.derivative()(beta))*radius_beta
    assert arb("1.9")*arb(".005")-arb("2.5")*arb(".005")**2>arb(".005")
    level = inverse(disk(acb(0)))
    phases = []
    for j in range(2,12):
        level = J(level)
        if j>=10:
            c,r = displacement(level)
            phases.append(disk(c/c.conjugate(),2*r/(abs(c)-r)))
    for (c,r),target,limit in zip(phases,[acb(".0671","-.9978"),acb(".7882","-.6155")],
                                   [arb(".031"),arb(".017")]):
        assert abs(c-target)+r<limit

    A = multiply(exact_Q,disk(beta,radius_beta))
    B = J(A)
    for (c,r),target,limit in zip([A,B],[acb("-.097995","-.250406"),acb(".138316","-.710127")],
                                  [arb("2e-6"),arb("3e-6")]):
        assert abs(c-target)+r<limit
    queue = []
    entering = 0
    length = abs(A[0]-B[0])
    radius = length/200+max(A[1],B[1])
    for j in range(100):
        fraction = arb(2*j+1)/200
        piece = disk((1-fraction)*A[0]+fraction*B[0],radius)
        assert abs(piece[0])+piece[1]<arb("1.7")
        f = table(piece)
        assert f[0].real>f[1] and f[0].imag>f[1]
        square = multiply(f,f)
        assert abs(square[0])+square[1]<arb("1.7")
        for step in range(16):
            if abs(piece[0]-beta)+piece[1]+radius_beta<arb(".005"):
                entering = max(entering,step)
                break
            queue.append(invQ(piece))
            piece = J(piece)
        else:
            raise AssertionError("cover failed to reach the terminal disk")
    queue.append(invQ(disk(beta,arb(".005")+radius_beta)))
    largest_modulus,largest_imaginary = arb(0),arb(-2)
    for A in queue:
        for _ in range(8):
            A = J(A)
        c,r = displacement(A)
        for phase in phases:
            w,s = multiply(phase,(c.conjugate(),r))
            t = (abs(w)+s).upper()
            R = (arb("1.06")*t).upper()
            extra = koenigs_error(R)
            assert t<arb(".04") and R>t+extra
            image = disk(beta+w,radius_beta+s+extra)
            for _ in range(8):
                image = Tbar(image)
            largest_modulus = max(largest_modulus,(abs(image[0])+image[1]).upper())
            largest_imaginary = max(largest_imaginary,(image[0].imag+image[1]).upper())
    assert largest_modulus<arb("1.79") and largest_imaginary<0
    print("Reflection disks, phases, max entry steps, max modulus, max imaginary:",
          len(queue),len(phases),entering,largest_modulus,largest_imaginary,flush=True)


if __name__ == "__main__":
    reflection()
