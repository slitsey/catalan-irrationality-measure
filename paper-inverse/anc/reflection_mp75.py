"""Appendix A.1: first independent reproduction of the reflection covering, in
75-digit disk arithmetic (mpmath) without directed rounding.

Written independently of reflection.py.  Uses Lanford's table through
degree 25 with error 5.501e-13, recomputes beta by Newton's method, and
repeats the covering, branch and inverse-comparison rules of Appendix A.1.
Prints the number of test disks (997, including the terminal disk), the
largest output modulus and the largest output imaginary part; it checks
both phases for every disk.

Run:  python reflection_mp75.py
If mpmath is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
import mpmath as mp

mp.mp.dps = 75
COEFFICIENTS = """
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
-1.249320059243689e-22 -1.0770612046e-23 1.8727468082e-24
""".split()


def validate_reflections():
    # High precision disk arithmetic with a stronger input enclosure.
    epsilon = mp.mpf("5.501e-13")
    coeffs = list(map(mp.mpf, COEFFICIENTS))
    f = lambda w: mp.polyval(coeffs[::-1], w)
    df_coeffs = [k * a for k, a in enumerate(coeffs)][1:]
    df = lambda w: mp.polyval(df_coeffs[::-1], w)
    q = f(1)
    Q = q**2
    Qerr = mp.mpf("5e-13")
    a = -q

    def conj(disk):
        c, r = disk
        return c.conjugate(), r

    def product(left, right):
        c, r = left
        d, s = right
        return c*d, abs(c)*s + abs(d)*r + r*s + mp.mpf("1e-66")

    def divided(disk):
        c, r = disk
        return c/Q, (r + Qerr*abs(c/Q))/(Q - Qerr)

    def root(disk):
        c, r = disk
        assert abs(c) > r
        assert abs(c.imag) > r or c.real > 0 or r == 0
        return mp.sqrt(c), r/(2*mp.sqrt(abs(c)-r))

    def fdisk(disk):
        c, r = disk
        assert abs(c) + r < mp.mpf("1.8")
        return f(c), epsilon + abs(df(c))*r + mp.mpf(".33")*r**2

    def inverse(disk):
        y, e = disk
        c = mp.findroot(lambda w: f(w)-y, (1-y)/(-df(0)), df=df)
        delta = e + epsilon + abs(f(c)-y)
        slope = abs(df(c))
        discriminant = slope**2 - mp.mpf("1.32")*delta
        if discriminant <= 0:
            raise ValueError
        r = mp.mpf("1.001") * 2*delta/(slope+mp.sqrt(discriminant))
        if abs(c) + r >= mp.mpf("1.7"):
            raise ValueError
        assert delta + mp.mpf(".33")*r**2 < slope*r
        # A non-real y requires the inverse on the opposite open side.
        assert (abs(y.imag) <= e or abs(c.imag) > r and y.imag*c.imag < 0)
        return c, r

    def J(disk):
        c, r = conj(disk)
        if c.real < 0 and c.imag == 0:
            assert r < abs(c)
            rho = r / (2*mp.sqrt(abs(c)-r))
            return inverse((mp.sqrt(c)/a, rho/a + abs(mp.sqrt(c))*epsilon/(a*(a-epsilon))))
        w = root((c, r))
        y = product(w, (1/a, epsilon/(a*(a-epsilon))))
        try:
            return inverse(y)
        except ValueError:
            first = inverse(product((a, epsilon), w))
            second = inverse(root(first))
            third = inverse(root(divided(second)))
            return divided(third)

    def Tbar(disk):
        val = fdisk(disk)
        return conj(product((Q, Qerr), product(val, val)))

    b0 = mp.mpc("-.613897", "-1.568683")
    b = mp.findroot(lambda x,y: (lambda z: (z.real,z.imag))(Q*f(mp.mpc(x,y))**2-mp.mpc(x,-y)),
                    (b0.real,b0.imag))
    beta = mp.mpc(b[0], b[1])
    br = mp.mpf("3e-6")
    assert abs(Tbar((beta, 0))[0]-beta) + Tbar((beta, 0))[1] + br + mp.mpf("2.5")*br**2 < abs(2*Q*f(beta)*df(beta))*br
    w = inverse((mp.mpc(0), mp.mpf(0)))
    phases = []
    for j in range(2, 12):
        w = J(w)
        if j >= 10:
            c, r = w
            l = abs(c-beta) + r + br
            e = l*((1-l/mp.mpf("1.56"))**(-2)-1)
            c, r = c-beta, r+br+e
            phases.append((c/c.conjugate(), 2*r/(abs(c)-r)))

    first = product((Q,Qerr), (beta,br))
    last = J(first)
    queue = []
    ini_re = mp.inf
    ini_im = mp.inf
    ini_square = mp.mpf(0)
    for j in range(100):
        unit = mp.mpf(2*j+1)/200
        center = first[0]*(1-unit)+last[0]*unit
        radius = abs(last[0]-first[0])/200 + max(first[1],last[1])
        segment_disk = center, radius
        fsegment = fdisk(segment_disk)
        fc, fr = fsegment
        ini_re = min(ini_re, fc.real-fr)
        ini_im = min(ini_im, fc.imag-fr)
        sq, sr = product(fsegment, fsegment)
        ini_square = max(ini_square, abs(sq)+sr)
        assert abs(center)+radius < mp.mpf("1.7")
        for step in range(16):
            if abs(segment_disk[0]-beta)+segment_disk[1]+br < mp.mpf(".005"):
                break
            queue.append(divided(segment_disk))
            segment_disk = J(segment_disk)
        else:
            raise AssertionError("segment failed to enter invariant disk")
    assert ini_re > 0 and ini_im > 0 and ini_square < mp.mpf("1.7")
    queue.append(divided((beta, mp.mpf(".005")+br)))
    max_out = mp.mpf(0)
    max_im = -mp.inf
    for disk in queue:
        for _ in range(8):
            disk = J(disk)
        c, r = disk
        l = abs(c-beta)+r+br
        e = l*((1-l/mp.mpf("1.56"))**(-2)-1)
        coord = c-beta, r+br+e
        for phase in phases:
            c, r = product(phase, conj(coord))
            t = abs(c)+r
            s = mp.mpf("1.06")*t
            e = s*((1-s/mp.mpf("1.56"))**(-2)-1)
            assert t < mp.mpf(".04") and s > t+e
            image = beta+c, br+r+e
            for _ in range(8):
                image = Tbar(image)
            c, r = image
            max_out = max(max_out, abs(c)+r)
            max_im = max(max_im, c.imag+r)
    assert max_out < mp.mpf("1.79") and max_im < 0
    print("Reflection disks:", len(queue), "max modulus", mp.nstr(max_out,12),
          "max imaginary part", mp.nstr(max_im,12))


if __name__ == "__main__":
    validate_reflections()
