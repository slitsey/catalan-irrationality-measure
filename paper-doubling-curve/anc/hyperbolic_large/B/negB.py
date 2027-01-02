"""Negative controls for group B (each must FAIL; exit 0 iff every control fails).
(n1) test (8) for the pencil A - z D/delta, which has a genuine kernel on |z|=1 (z=1):
     the whole-circle contraction must not be certified.
(n2) test (7) at d=9.9995 with the trial centre from d=5 (wrong solution): must not close.
(n3) identification with a centre whose U(1) has the wrong sign: monotonicity/scale check must fail."""
import sys, numpy as np
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pencil as pc
from pencil import a, mat, col, ri, aug, err
ok = True
pc.conf(116, '1.16')
u, l = pc.start()
for t in range(2000, 9999, 500): u, l = pc.gen(u, l, a(t) / 1000, 6)
d = a(9999500) / 1000000
u, l = pc.gen(u, l, d, 6)
# genuine run for reference
cert, U2, L2, T2 = pc.show(u, l, d, a(500) / 1000000, 0)
print('reference cell (8) certified:', cert)
# n1: scale D by 1/delta
H, hh, high, f, fh, fd, fdh, dat = pc.under(u, l, d)
A, T = pc.initM(H); A = A.mid(); T = T.mid()
Inv = np.linalg.inv(np.array(A.tolist(), float)); Dm = Inv @ np.array(T.tolist(), float)
delta = max(abs(np.linalg.eigvals(Dm)))
Ts = mat((np.array(T.tolist(), float) / delta).tolist())
S, base = pc.circle(A, Ts)
test = aug(base, S * col(high), [x / a(delta) for x in hh[:-1]] + [hh[-1]])
b = np.array(test.tolist(), float)
try:
    z = np.linalg.solve(np.eye(len(b)) - b, np.ones(len(b)))
    zc = col(z.tolist())
    c1 = all(x > 0 and y < x for x, y in zip(zc.entries(), (test * zc).entries()))
except Exception:
    c1 = False
print('n1 rescaled pencil certified (must be False):', c1); ok &= not c1
# n2: wrong centre
pc.conf(116, '1.16')
u5, l5 = pc.start()
for t in range(2000, 5000, 500): u5, l5 = pc.gen(u5, l5, a(t) / 1000, 6)
u5, l5 = pc.gen(u5, l5, a(5), 6)
try:
    c2, *_ = pc.show(u5, l5, d, a(500) / 1000000, 0)
except ValueError as e:
    c2 = False; print('n2 raised', e)
print('n2 wrong centre accepted (must be False):', c2); ok &= not c2
# n3: identification on a perturbed solution (U -> U + .05, so U(1) != 0 is not what breaks; use -U)
try:
    pc.identify(U2 * (-1), L2, T2, d + err(a(500) / 1000000)); c3 = True
except ValueError as e:
    c3 = False; print('n3 raised', e)
print('n3 identification of -U passed (must be False):', c3); ok &= not c3
print('B NEGATIVE CONTROLS', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
