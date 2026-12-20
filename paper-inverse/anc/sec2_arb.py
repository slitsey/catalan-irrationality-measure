"""Section 2 (Lemma 2.1 and Section 2.2-2.3): independent reproduction in
160-bit ball arithmetic (python-flint arb/acb).

Written independently of sec2_rational.py.  It transcribes Lanford's
Table 1 (all 40 entries) and recomputes: the three tail groups and the
total error at 1 and 1.8; the coefficient sums of p, p', p'' at 1.8; Re p' <
-.7 on |t| <= 1.7; |Q_* - Q_c| < 6e-9; the bounds (Tbounds) for T, T', T'';
the table residuals and derivative errors; the displacements, the relative
real and imaginary parts of V_j and the squared Koenigs ratio error for
j = 8, 9; the Rouche margin; the endpoints of the two-step multiplier
mu in (0.25768, 0.25874); and the scalar and length products for the
nontangential sequence in the proof of Theorem 9.

Run:  python sec2_arb.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True

from flint import acb, arb, ctx

ctx.prec = 160
# Lanford, Table 1. Only eight significant digits needed after row 9.
entries = """
1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8
-2.77305116e-10 -3.02842702e-10 2.67058928e-11 9.96229164e-13
-3.62420298e-13 2.17965774e-14 1.52923289e-15 -3.18472878e-16
1.13467210e-17 1.88167605e-18 -2.27561256e-19 -9.82244762e-22
2.06412975e-21 -1.24932005e-22 -1.07706120e-23 1.87274680e-24
-2.57770821e-26 -1.55419045e-26 1.28044346e-27 5.58505879e-29
-1.52783469e-29 5.04174266e-31 1.01653680e-31 -1.00690e-32
-5.24253e-34 1.72437e-34 -1.31439e-35 -1.85830e-38 8.05506e-38
-6.26717e-39 1.76882e-40
""".split()
table = list(map(arb, entries))
p = [arb(i) / 10**9 for i in
     (10**9, -1527632997, 104815195, 26705671, -3527410, 81601, 25285, -2556, -97, 28)]
q_center = arb(".15962844")

def derivative(coefs):
    return [i*c for i, c in enumerate(coefs) if i]

def eval_poly(coefs, z):
    return sum(c * z**i for i, c in enumerate(coefs))

def coefficient_norm(coefs, radius):
    return eval_poly(list(map(abs, coefs)), radius)

def emit(label, *values):
    print(label, *(f"{float(v.mid()):.10g}" for v in values))

p1 = derivative(p)
p2 = derivative(p1)
for radius in (arb("1"), arb("1.8")):
    tail = [sum(abs(table[i]) * arb("1.00001") * radius**i for i in group)
            for group in (range(10, 13), range(13, 17), range(17, 41))]
    error = arb("5.5e-13") + sum(tail)
    error += sum(abs(table[i] - p[i]) * radius**i for i in range(1, 10))
    emit(f"tails and total at {radius}", *tail, error)
    assert error < (arb("6e-9") if radius == 1 else arb("6e-7"))

r = arb("1.8")
bounds = [coefficient_norm(coefs, r) for coefs in (p, p1, p2)]
emit("polynomial absolute sums", *bounds)
assert all(value < arb(limit) for value, limit in zip(bounds, ("4.29", "2.26", ".66")))
assert p1[0] + coefficient_norm(p1[1:], arb("1.7")) * arb("1.7") + arb("6e-6") < arb("-.7")
assert abs(eval_poly(p, arb(1))**2 - q_center) + arb("6e-9") * arb(".8") < arb("6e-9")

a, b, c = bounds
e, e1, e2 = map(arb, ("6e-7", "6e-6", "1.2e-4"))
dq = arb("6e-9")
t_error = dq*(a+e)**2 + q_center*(2*a+e)*e
tp_error = 2*dq*(a+e)*(b+e1) + 2*q_center*(e*(b+e1)+a*e1)
tpp_bound = 2*(q_center+dq)*((b+e1)**2+(a+e)*(c+e2))
emit("T, T prime errors and T second derivative bound", t_error, tp_error, tpp_bound)
assert t_error < arb("1e-6") and tp_error < arb(".00002") and tpp_bound < 5

rows = [(692835, 0, 0, 0), (-683218, 0, -1083, 0),
        (478970, -1425983, 286, -1011), (-942867, -1061938, -1393, -1048),
        (-295986, -1634310, -432, -1715), (-728482, -1447444, -1117, -1572),
        (-531968, -1593987, -794, -1753), (-645412, -1538450, -980, -1697),
        (-592807, -1575787, -891, -1742), (-613897, -1568683, -925, -1737)]
z = [acb(x, y)/10**6 for x, y, _, _ in rows]
v = [acb(x, y)/1000 for _, _, x, y in rows]
rho = arb(".0002")
phase = acb(1)
for j, point in enumerate(z):
    f = eval_poly(p, point)
    assert abs(point) < arb("1.69")
    if j == 0:
        emit("first residual", abs(f))
        assert abs(f) < arb("3e-7")
        continue
    target = z[j-1] if j < 9 else point
    residual = abs(q_center*f*f - target.conjugate())
    derivative_error = abs(2*q_center*f*eval_poly(p1, point) - v[j])
    emit(f"row {j+1} residual, derivative error, |v|", residual, derivative_error, abs(v[j]))
    assert residual < arb("3e-6") and derivative_error < arb(".001") and abs(v[j]) > arb("1.04")
    phase = phase.conjugate() * v[j]**2
    if j in (7, 8):
        displacement = point - z[-1]
        test = phase * displacement**2
        x = (abs(displacement)+2*rho)/(abs(z[-1].imag)-rho)
        U = (1-x)**-2 - 1
        V = (1+x)*(1-x)**-3 - 1
        ratio_error = (1+(U+V)/(1-V))**2-1
        emit("  displacement, relative real phase, relative imaginary phase, squared ratio error",
             abs(displacement), abs(test.real)/abs(test), abs(test.imag)/abs(test), ratio_error)
        assert arb(".020") < abs(displacement) < arb(".045")
        assert abs(test.real) < abs(test.imag)/4
        assert ratio_error < arb(".49")
margin = arb("1.038")*rho - (rho+arb("4e-6")+arb("2.5")*rho**2)
assert margin > 0
derivative_uncertainty = arb(".001") + tp_error + 5*rho
assert (abs(v[-1])+derivative_uncertainty)**-2 > arb(".25")
assert (abs(v[-1])-derivative_uncertainty)**-2 < arb(".27")
assert (abs(v[-1])+derivative_uncertainty)**-2 > arb(".25768")
assert (abs(v[-1])-derivative_uncertainty)**-2 < arb(".25874")
emit("Rouche margin and inverse multiplier endpoints", margin,
     (abs(v[-1])+derivative_uncertainty)**-2, (abs(v[-1])-derivative_uncertainty)**-2)

# Theorem 9: the nontangential sequence at the index 8.
w8 = z[7]-z[-1]
b8 = z[-1]
dot = (w8*b8.conjugate()).real
upper = dot+2*rho*abs(b8)+rho*abs(w8)+2*rho**2
lengths = (abs(w8)+2*rho)*(abs(b8)+rho)
assert upper < arb("-.026") and lengths < arb(".076")
assert (1-arb(".03"))**-2-1 < arb(".064")
emit("Theorem 9 scalar product bound, length product bound", upper, lengths)
