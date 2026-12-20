"""Appendices A.5 and A.6: independent reproduction in 192-bit ball arithmetic.

Written independently of rays.py and fourlevels.py.  It uses only
Lanford's table (degree 24) and computes the centers afresh by Newton's
method, certifying each disk by a Rouche comparison.

  centers, margins: center disks, curvature bounds of (G4), the return
                    derivative, separations and the wide-range margins;
  rays (App. A.6):  invariance of the inner disk D_0 and the covering-disk
                    step counts along the odd radii and the limiting tube;
  minors (App. A.5):(R1), (R1b), (R3), the raw minor over 79,401 pairs and
                    the loop over 1 <= k <= 39 with direct evaluations.

Run:  python rays_fourlevels_rerun.py              (everything)
      python rays_fourlevels_rerun.py --rays-only  (skip Appendix A.5)
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True

from flint import acb, acb_poly, arb, ctx

ctx.prec = 192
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

def a(s):
    return arb(str(s))


def box(z, radius):
    return z + acb(arb(0, radius), arb(0, radius))


p = acb_poly([acb(x) for x in TABLE])
qc = p(1).real**2
tc = qc * p**2
dt = tc.derivative()
Q = arb(qc, a(6e-13))


def solve(poly, guess, target):
    derivative = poly.derivative()
    for _ in range(18):
        guess = (guess - (poly(guess) - target) / derivative(guess)).mid()
    return guess


def centers():
    roots, radii = [], []
    for j in range(1, 21):
        poly = p if j == 1 else tc
        target = roots[-1].conjugate() if roots else acb(0)
        guess = {1: acb(".7"), 2: acb("-.7"), 3: acb(".5", "-1.4")}.get(j, target)
        # The later Newton runs start from the previous lower-side center.
        if j > 3:
            guess = roots[-1]
        x = solve(poly, guess, target)
        rho = a(1e-12 if j == 1 else 1e-11 if j == 2 else 2e-11)
        model_error = a(5.501e-13 if j == 1 else 5e-12 if j <= 3 else 8e-12)
        assert abs(poly(x)-target) + model_error + (radii[-1] if radii else 0) + 3*rho**2 < abs(poly.derivative()(x))*rho
        roots.append(x)
        radii.append(rho)
    beta = acb("-.61389734557342", "-1.56868279301835")
    rho = a(2e-11)
    assert abs(tc(beta)-beta.conjugate()) + a(8e-12) + rho + 3*rho**2 < abs(dt(beta))*rho
    return roots, radii, beta


def rays(roots,beta):
    a0 = abs(p(acb(".12"))) + a(7e-13)
    d0 = sum(i*abs(acb(c))*a(".22")**(i-1) for i,c in enumerate(TABLE) if i) + a(7e-12)
    invariance = abs(tc(acb(".12"))-a(".12")) + a(1e-11) + (qc+a(6e-13))*a(".1")*d0*(2*a0+a(".1")*d0)
    print("D invariance:", invariance, flush=True)
    assert invariance < a(".1")
    assert abs(p(acb("1.69")))+a(7e-13)<a("1.21")
    assert p(acb(".24")).real-a(7e-13)>a(".6")
    assert qc-a(6e-13)>a(".159")
    assert qc+a(6e-13)<a(".16")
    for j, z in [(j, roots[j-1]) for j in range(3,20,2)] + [(0,beta)]:
        s = a(1)
        rows = []
        for _ in range(500 if j else 150):
            rows.append((z*(1-s), a(".1")*abs(z)*s+a(3e-11)))
            s *= a(".95")
        if j:
            rows.append((z, a("1.1")*abs(z)*s+a(3e-11)))
        max_count = 0
        path_bound = a(0)
        for x, r in rows:
            count = 0
            while not abs(x-a(".12"))+r<a(".1"):
                assert abs(x)+r<a("1.7"), (j, count, x, r)
                path_bound = path_bound.max(abs(x)+r)
                r = (abs(dt(x))+a(".00002")+a("2.5")*r)*r+a(1e-11)
                x = tc(x).mid()
                count += 1
                assert count <= 30
            max_count = max(max_count,count)
        assert path_bound < a("1.69")
        print("ray", j, max_count, path_bound, flush=True)


def correction(u,v,t,k,h):
    s = v/u
    base = (u/t)**k/(1-s**h)
    c = base*(1-s**(h+k))
    b = base*(v/t)**h*(1-s**k)
    return 1-c+b, k*abs(c)+(k+h)*abs(b)


def rank_checks(roots,radii):
    u,v,z,d = [acb(arb(x.real,r)) if i<2 else box(x,r) for i,(x,r) in enumerate(zip(roots[:4],radii[:4]))]
    r = abs(z)
    D = abs(d)/r
    # The four-site inequalities are scale invariant, except for the curvature.
    assert a(".944")<D<a(".9441")
    assert abs(v)<abs(u)<a(".49")*abs(d)
    C = z.conjugate()/d/(dt(d)+acb(arb(0,a(2e-5)),arb(0,a(2e-5))))
    assert abs(C.imag)>a(".14") and abs(C)<a(".62")
    print("four-site D, C:",D,C, flush=True)
    theta, phi = z.arg(), d.arg()
    zp = [acb((j*theta).cos(), (j*theta).sin()) for j in range(1001)]
    dp = [D**j * acb((j*phi).cos(), (j*phi).sin()) for j in range(1001)]
    assert min(abs(f.imag).lower() for f in zp[1:500])>a(".005")
    assert min(abs(f.imag).lower() for f in zp[1:1001])>a(".0001")
    low = a(40)
    high = a(0)
    ratio = a(0)
    for t in [z,d]:
        for k in range(1,40):
            for h in range(1,201):
                f,df = correction(u,v,t,k,h)
                low = low.min(abs(f).lower())
                high = high.max(abs(f).upper())
                ratio = ratio.max((df/abs(f)).upper())
            for j in range(-10,10):
                # Range enclosure for (v/u)^h when h > 200.
                q = arb(a(j)/100+a(".005"),a(".005"))
                c = (u/t)**k*(1-q*(v/u)**k)/(1-q)
                f = 1-c+acb(arb(0,a(1e-50)),arb(0,a(1e-50)))
                df = k*abs(c)+a(1e-50)
                low = low.min(abs(f).lower())
                high = high.max(abs(f).upper())
                ratio = ratio.max((df/abs(f)).upper())
    assert low>a(".25") and high<40 and ratio<16
    print("R3 enclosure:",low,high,ratio,flush=True)

    def cross(a,b):
        return a.real*b.imag-a.imag*b.real

    def minor(V,l,m):
        x,y = V[0]
        a,b = V[l]
        c,d = V[m]
        return y*cross(a,c)+b*cross(c,x)+d*cross(x,a)

    pairs = [(l,m) for l in range(1,200) for m in range(l+1,500)]
    raw = list(zip(zp,dp))
    rawmin = min(abs(minor(raw,l,m)).lower() for l,m in pairs)
    print("raw minor minimum:",rawmin,flush=True)
    assert rawmin>a(1e-8)
    tau = (v/u).real
    ep = [a(80)*a(".49")**e for e in range(140)]
    n_direct = largest_h = 0
    min_direct = a(1)
    for k in range(1,40):
        def subbasis(c):
            return [(zp[j]-(c/z)**k*(c/r)**j,dp[j]-(c/d)**k*(c/r)**j) for j in range(500)]
        U,V = subbasis(u),subbasis(v)
        cache = {}
        for l,m in pairs:
            gu,gv = minor(U,l,m),minor(V,l,m)
            lower = abs(gu)-a(".987")*abs(gv)
            if not lower>ep[k+1] and abs(gv)>0:
                lower = lower.max(abs(cross(gu,gv))/abs(gv))
            assert lower>ep[k+100], (k,l,m,lower)
            h = 1
            while not lower>ep[k+h]:
                if not abs(gu-tau**h*gv)>ep[k+h]:
                    if h not in cache:
                        cache[h] = [(zp[j]*correction(u,v,z,k+j,h)[0],dp[j]*correction(u,v,d,k+j,h)[0]) for j in range(500)]
                    margin = abs(minor(cache[h],l,m)).lower()
                    assert margin>0, (k,l,m,h,margin)
                    min_direct = min_direct.min(margin)
                    n_direct += 1
                    largest_h = max(largest_h,h)
                h += 1
        if k in (1,5,10,20,30,39):
            print("R5 completed k=",k,flush=True)
    print("R5 direct:",n_direct,largest_h,min_direct,flush=True)


def auxiliary_margins(roots, radii, beta):
    def majorant(poly, radius):
        return sum(abs(c)*radius**i for i,c in enumerate(poly.coeffs()))

    radius = a("1.7")
    poly = majorant(p,radius)
    df = majorant(p.derivative(),radius)
    ddf = majorant(p.derivative().derivative(),radius)
    eps = a("5.501e-13")
    q = arb(p(1).real,eps)
    q_error = eps*(2*abs(p(1).real)+eps)
    assert q_error*poly**2 + Q*eps*(2*poly+eps)<a(1e-11)
    assert 2*Q*(poly+eps)*(df+10*eps)<4
    assert 2*q_error*poly*df+2*Q*eps*(10*poly+df+10*eps)<a(3e-11)
    assert 2*Q*((df+10*eps)**2+(poly+eps)*(ddf+200*eps))<5

    station = box(beta,a(2e-11))
    dd = acb(arb(0,a(3e-11)),arb(0,a(3e-11)))
    kappa = abs(dt(station)+dd)**2
    assert a("3.8717")<kappa<a("3.8719")
    assert abs(dt(station)+dd)+a(".01")<2
    odd = [abs(w)+arb(0,r) for w,r in zip(roots,radii)]
    for j in range(2,20,2):
        assert all(odd[j]>x for x in odd[:j])
        assert odd[j]>odd[j+1]
    assert abs(station)<a("1.69")

    u, v, z, d = [box(w,r) for w,r in zip(roots[:4],radii[:4])]
    s2, s3, s4 = [dt(w)+dd for w in (v,z,d)]
    assert abs(s2)>a("1.06") and abs(s2)<a("1.1")
    assert abs(s3)>a("1.03") and abs(z*s3/Q)<11
    assert abs((z*s3/Q).imag)>4
    assert abs(s4)>a("1.7")
    h = 2*(acb(TABLE[1])+dd)*Q**2*(p.derivative()(u)+dd)**2
    assert a(".03")<abs(h)<1
    h = h*s2**2/q
    assert abs(h)>a(".06")
    h = h.conjugate()*s3**2/q
    assert abs(h)<9
    h = h.conjugate()*s4**2/q
    assert abs(h)>a(".06")
    assert (abs(u)/abs(v)).log()>a(".013")
    assert (abs(d)/abs(u)).log()>a(".6")
    assert (abs(u)/abs(v)).log()<1
    assert a(10)**5*abs((abs(d)/abs(z)).log())>400

    # Exact interval checks at the smallest exponents in the wide estimates.
    rho = a(".9441")
    assert rho**500<a(3.3e-13) and rho**1000<a(1.1e-25)
    assert 500*rho**500<a(2e-10) and 1000*rho**1000<a(2e-22)
    assert 200*rho**500*516<a(1e-6)
    L = 310*(5*rho**500*a(".49")**3 + 3*a(".49")**503)
    derivative = 310*(5*rho**500*33*a(".49")**3+3*533*a(".49")**503)/4
    assert L<a(6e-11) and derivative<a(2e-9)
    print("return, center ordering, curvature, separations and wide margins passed",flush=True)


if __name__ == "__main__":
    roots,radii,beta = centers()
    auxiliary_margins(roots,radii,beta)
    rays(roots,beta)
    if "--rays-only" not in sys.argv:
        rank_checks(roots,radii)
