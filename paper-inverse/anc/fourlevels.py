"""Appendix A.5 (Theorem 11): finite inequalities for six powers at four levels.

Checks (R1), (R1b), (R3), the raw minor (Rraw) over the 79,401 pairs
1 <= l < 200, l < m < 500, and the loop over 1 <= k <= 39 behind (R5),
with direct evaluations of G(V_0, V_l, V_m) where they are needed.
Outward-rounded ball arithmetic (python-flint arb/acb, 160 bits).
Every inequality is decided on enclosures.  Stops with an AssertionError
if any inequality fails.

The center disks of the first four levels are those of Appendix A.4
(checked by centers.py).

Run:  python fourlevels.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import acb as C, arb as R, ctx

ctx.prec = 160

# Lanford, Table 1, through the coefficient of t^24 (Section 2.2).
p = list(map(R, """1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8
-2.77305116e-10 -3.02842702e-10 2.67058928e-11 9.96229164e-13
-3.62420298e-13 2.17965774e-14 1.52923289e-15 -3.18472878e-16
1.13467210e-17 1.88167605e-18 -2.27561256e-19 -9.82244762e-22
2.06412975e-21 -1.24932005e-22 -1.07706120e-23""".split()))
assert len(p) == 25


def pd(z):
    v = d = C(0)
    for c in reversed(p):
        d, v = d*z+v, z*v+c
    return v, d


q = sum(p)
Q = q*q
# Rounded centers of the first four levels (scaled plane), units 10^-14.
raw4 = [(69283521707339, 0), (-68321842108057, 0),
        (47896955197994, -142598281635614),
        (-94286722050437, -106193761212432)]
centers = [C(x, y)/10**14 for x, y in raw4]


def ball(r):
    return R(0, r)


def box(r):
    return C(ball(r), ball(r))


def f(z):
    return pd(z)[0]+box("7e-13")


q2 = Q+ball("6e-13")


def der(z):
    v, d = pd(z)
    return 2*q2*(v+box('7e-13'))*(d+box('7e-12'))


u = centers[0].real+R(0, '1e-12')
v = centers[1].real+R(0, '1e-11')
z, d = (x+box('2e-11') for x in centers[2:4])
r, s = abs(z), abs(d)
x, y, t, D = u/r, v/r, v/u, s/r
# (R1)
assert R('.944') < D < R('.9441')
assert abs(v)/s < u/s < R('.49') and abs(t) < R('.987')
transport = z.conjugate()/(d*der(d))
assert abs(transport.imag) > R('.14') and abs(transport) < R('.62')
print('(R1) D =', D.mid().str(10), ' C_* =', transport.mid().str(6), flush=True)
# (R1b)
assert all(abs((z.arg()*j).sin()) > R('.005') for j in range(1, 500))
assert all(abs((z.arg()*j).sin()) > R('.0001') for j in range(1, 1001))
H = 100
K = 40
limit = 500
L = 200


def one_site(Y):
    X, Y0 = u/abs(Y), v/abs(Y)
    w = Y.arg()
    for k in range(1, K):
        for h in range(1, 201):
            a = X**k*(1-t**(h+k))/(1-t**h)
            b = X**k*Y0**h*(1-t**k)/(1-t**h)
            value = (C(0, k*w).exp()-a+b*C(0, -h*w).exp())
            assert R('.25') < abs(value) < 40
            assert k*abs(a)+(k+h)*abs(b) < 16*abs(value)
        # h > 200: vary t^h through intervals of length .01, the last term is negligible.
        for i in range(-10, 10):
            T = R(2*i+1, 1)/200
            a = X**k*(1-T*t**k)/(1-T)
            val = C(0, k*w).exp()-a
            assert R('.26') < abs(val) < 39 and k*abs(a) < 15*abs(val)


one_site(z)
one_site(d)
assert abs(t)**200 < R('.09')
print('PASS: (R1), (R1b), (R3) corrected column bounds and transport', flush=True)


def cross(a, b):
    return a.real*b.imag-a.imag*b.real


def triple(a, b, c):
    return a[1]*cross(b[0], c[0])-b[1]*cross(a[0], c[0])+c[1]*cross(a[0], b[0])


# Columns scaled by r^(-j); powers of unit phases by multiplying the angle.
rawcols = [(C(0, z.arg()*j).exp(), D**j*C(0, d.arg()*j).exp()) for j in range(limit)]
X = [x**j for j in range(limit+K+1)]
den = [t**j for j in range(H+1)]
count = 0
rawmin = R(1)
for l in range(1, L):
    for m in range(l+1, limit):
        g = abs(triple(rawcols[0], rawcols[l], rawcols[m]))
        assert g > R('1e-8')
        rawmin = min(rawmin, g.lower())
        count += 1
assert count == 79401
print('PASS: raw minor over', count, 'pairs, minimum >', rawmin.str(8), flush=True)


def corrected(k, h):
    out = []
    for j in range(limit):
        a = X[j+k]*(1-t**(h+j+k))/(1-den[h])
        b = X[j+k]*(1-t**(j+k))/(1-den[h])
        out.append(tuple(rawcols[j][i]-(a-b*(v/P)**h)*(r/P)**k for i, P in enumerate((z, d))))
    return out


def removed(k, root):
    return [tuple(rawcols[j][i]-(root/P)**k*(root/r)**j for i, P in enumerate((z, d)))
            for j in range(limit)]


direct_total = 0


def test(k):
    global direct_total
    au, av = removed(k, u), removed(k, v)
    table = {}
    err = [R(80)*R('.49')**(k+h) for h in range(H+1)]
    for l in range(1, L):
        for m in range(l+1, limit):
            a = triple(au[0], au[l], au[m])
            b = triple(av[0], av[l], av[m])
            # Distance from a to the real line through b, also using |t| < .987.
            dist = max(abs(a)-R('.987')*abs(b), abs(cross(a, b))/abs(b))
            if dist > err[1]:
                continue
            assert dist > err[H], (k, l, m, dist)
            for h in range(1, H):
                if dist > err[h]:
                    break
                if abs(a-den[h]*b) > err[h]:
                    continue
                if h not in table:
                    table[h] = corrected(k, h)
                cols = table[h]
                assert abs(triple(cols[0], cols[l], cols[m])) > 0, (k, l, m, h)
                direct_total += 1
    print('k =', k, ' largest h evaluated directly:', max(table, default=0), flush=True)
    return max(table, default=0)


largest = max(test(k) for k in range(1, K))
assert largest <= 14
print('PASS: corrected minors for 1 <= k <= 39; direct evaluations:', direct_total,
      ' largest h:', largest)
