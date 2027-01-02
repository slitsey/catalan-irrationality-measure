"""Negative controls for group C (each tightened/false claim must FAIL; exit 0 iff all fail).
(n1) graph residual claim max|Q_m| < 1e-40 on panel 8 (true value ~1e-32): must fail.
(n2) inverse test (28) at node 0 of panel 8 with the trial inverse taken from panel 0: must fail.
(n3) junction/limit claim with threshold 1e-40: must fail.
(n4) shell test with the preconditioner bound inflated 100x (B -> 100B): must fail on some panel."""
import sys, json
from pathlib import Path
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import clock_audit as ca
from clock_audit import ic, a, require
ok = True
e0, e1, fl, val = ic.cc.tb.verify(8, 60, 320, 116, 1, 0, False)
n1 = bool(val < a('1e-40')); print('n1 residual<1e-40 held (must be False):', n1, float(val)); ok &= not n1
ic.nd.init(116, 320)
D8 = ic.jac(8, ic.gnode(0, 120)); D0 = ic.jac(0, ic.gnode(0, 120))
Awrong = D0.mid().inv().mid()
res = ic.pointnorm(ic.eye(118) - Awrong * D8, ic.basisweights, ic.basisweights)
n2 = bool(res < a('0.00001')); print('n2 wrong inverse passes (28) (must be False):', n2, float(res)); ok &= not n2
try:
    center = json.loads((ic.nd.paper / 'anc/center.json').read_text())
    c = [a(q) / 2**384 for q in center]; p = ic.pol(c[2:])
    prev = c[:2] + (ic.nd.to_cheb * ic.nd.col([p(z) for z in ic.nd.pts])).entries()
    low = ic.nd.trialpt(0, a(-1))[1]
    er = ca.wnorm([x - y for x, y in zip(low, prev)])
    n3 = bool(er < a('1e-40')); print('n3 limit comparison < 1e-40 held (must be False):', n3, float(er))
except Exception as ex:
    n3 = False; print('n3 error', ex)
ok &= not n3
fails = 0
for ip in range(9):
    data = json.loads(ic.outpath(ip).read_text())
    try:
        ca.bounds(ip, 100 * data['maxnorm']);
    except (ValueError, SystemExit):
        fails += 1
n4 = fails == 0; print('n4 shell test with 100B passed on all panels (must be False):', n4, 'failing panels', fails); ok &= not n4
print('C NEGATIVE CONTROLS', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
