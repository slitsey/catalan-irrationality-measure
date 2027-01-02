"""One parameter interval: validated Newton-Kantorovich enclosure + criterion (C') on d in [d0-h, d0+h].
Usage: python -I cert_interval.py <d0num> <d0den> <hnum> <hden> <outjson> [--KT n --NX n --Nu n --tau num/den]
Exit code 0 iff all certified inequalities hold."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qcert as Q
from qcert import *
import numpy as np
from fractions import Fraction

def parse(argv):
    a = {"KT": 16, "NX": 24, "Nu": 20, "tau": "1/10", "R": "1", "claim_Lnn": "0", "wrong": "0"}
    pos = []
    i = 1
    while i < len(argv):
        if argv[i].startswith("--"):
            a[argv[i][2:]] = argv[i + 1]; i += 2
        else:
            pos.append(argv[i]); i += 1
    return pos, a

def frac(s):
    f = Fraction(s)
    return arb(f.numerator) / f.denominator

def init_guess(d0f, N=16):
    import mpmath as mp
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import fp
    c, r = fp.solve(2.0, fp.start2(N)); cc = c.copy()
    for dd in np.linspace(2.0, d0f, max(2, int(abs(d0f - 2) / 0.02) + 2))[1:]:
        cc, r = fp.solve(dd, cc)
    mp.mp.dps = 40
    Tc = [[mp.mpf(1)], [mp.mpf(0), mp.mpf(1)]]
    for k in range(2, N + 1):
        a = [mp.mpf(0)] + [2 * x for x in Tc[k - 1]]
        b = Tc[k - 2] + [mp.mpf(0)] * (len(a) - len(Tc[k - 2]))
        Tc.append([a[i] - b[i] for i in range(len(a))])
    a = [mp.mpf(0)] * (N + 1)
    for k in range(N + 1):
        for j, cf in enumerate(Tc[k]):
            a[j] += mp.mpf(float(cc[k])) * cf * mp.mpf(2) ** j
    a[0] -= 1
    root = mp.mpf(-1) / 2
    b = [mp.mpf(0)] * N
    cur = a[N]; b[N - 1] = cur
    for n in range(N - 1, 0, -1):
        cur = a[n] + root * cur; b[n - 1] = cur
    return [float(x) for x in b]

def run(pos, a):
    d0 = frac(pos[0] + "/" + pos[1]); h = frac(pos[2] + "/" + pos[3])
    d0f = float(d0)
    KT, NX, Nu = int(a["KT"]), int(a["NX"]), int(a["Nu"])
    tau = frac(a["tau"]); R = frac(a["R"])
    Q.setup(NX, KT, R, tau)
    t0 = time.time()
    if "load" in a:
        dd = json.load(open(a["load"]))
        ubl = [[arb(int(p[0])) * arb(2) ** int(p[1]) for p in row] for row in dd["ubar"]]
        if "perturb" in a:
            ubl[3][0] = ubl[3][0] + arb(a["perturb"])
    else:
        ut = init_guess(d0f + float(a["wrong"]))
        ubl = [[arb(c)] + [arb(0)] * (KT - 1) for c in ut][:Nu + 1]
        ubl += [[arb(0)] * KT for _ in range(Nu + 1 - len(ubl))]
        ubl, A0f = Q.newton(ubl, d0, Nu, iters=60, tol=1e-30, verbose=False)
    # approximate inverse at converged ubar
    S0 = build(ubl, d0, arb(0), Nu)
    cols0 = columns(S0, Nu)
    A0f = make_A0(cols0, Nu)
    A = make_A(A0f, Nu, S0.lam)
    A.A0.inv()   # raises unless certified invertible (A injective)
    assert sub(tm_const(1), mul(A.Linv, S0.lam)).norm() < 1
    Psi = residual(S0)
    Y = applyA(A, Psi).norm()
    res = {"d0": str(d0), "h": str(h), "tau": str(tau), "R": str(R), "KT": KT, "NX": NX, "Nu": Nu,
           "Y": float(Y)}
    # choose r
    r = max(Y * 8, arb(1e-30))
    ok = False
    for attempt in range(8):
        Sr = build(ubl, d0, r, Nu)
        cols = columns(Sr, Nu)
        Z, zl, tail, thG, thQ = zbound(Sr, Nu, A, cols)
        if Z < 1 and Y + Z * r <= r:
            ok = True
            break
        r = r * 4
    res.update({"r": float(r), "Z": float(Z), "Ztail": float(tail), "thetaG": float(thG), "thetaQ": float(thQ),
                "NK_ok": bool(ok)})
    if not ok:
        print(json.dumps(res)); return res, ubl, None
    # uniqueness radius rho_u: largest of 1e-k for which contraction holds
    rho = None
    for e in range(2, 14):
        rr = arb(2) ** (-(3 * e))
        if rr < r: break
        try:
            Sx = build(ubl, d0, rr, Nu)
            cx = columns(Sx, Nu)
            Zx = zbound(Sx, Nu, A, cx)[0]
            if Zx < 0.9 and Y + Zx * rr <= rr:
                rho = rr; res["rho_u"] = float(rr); res["rho_u_ex"] = [str(rr.mid().man_exp()[0]), str(rr.mid().man_exp()[1])]; res["Z_at_rho"] = float(Zx); break
        except ValueError:
            continue
    # lam polynomial and derivative enclosures
    lamp = arb_poly(ulist(S0.lam)[0])   # t-polynomial, exact arb coefficients
    d1 = tau - h
    assert d1 > 0
    e0, e1, e2 = r, ub(r / d1), ub(2 * r / d1 ** 2)
    lamd = [lamp, lamp.derivative(), lamp.derivative().derivative()]
    res["lam_poly"] = [str(c.mid()) for c in lamp.coeffs()]
    # subdivide t in [-h,h] into m pieces
    m = 40
    worst = None
    Lnn_lo = None
    Lp_signs = []
    pieces = []
    for j in range(m):
        lo = -h + 2 * h * j / m; hi = -h + 2 * h * (j + 1) / m
        T = lo.union(hi)
        l0 = lamd[0](T) + arb(0, e0)
        l1 = lamd[1](T) + arb(0, e1)
        l2 = lamd[2](T) + arb(0, e2)
        d = d0 + T
        Lp = -l0.log() - d * l1 / l0
        Lpp = -2 * l1 / l0 - d * (l2 / l0 - (l1 / l0) ** 2)
        Lnn = d ** 2 * (2 * d * Lp + d ** 2 * Lpp)
        lo_v = Lnn.lower()
        if Lnn_lo is None or lo_v < Lnn_lo:
            Lnn_lo = lo_v
        Lp_signs.append((float(lo.mid()), float(Lp.lower()), float(Lp.upper())))
        pieces.append(float(Lnn.lower()))
    res["Lnn_lower_min"] = float(Lnn_lo)
    res["Lnn_pieces_min_max"] = [min(pieces), max(pieces)]
    res["Lp_range"] = [min(x[1] for x in Lp_signs), max(x[2] for x in Lp_signs)]
    res["lam_at_d0"] = str(lamd[0](arb(0)) + arb(0, e0))
    res["time"] = time.time() - t0
    claim = float(a["claim_Lnn"])
    res["claim_Lnn"] = claim
    res["claim_holds"] = bool(Lnn_lo > claim)
    return res, ubl, (S0, A, r)

if __name__ == "__main__":
    pos, a = parse(sys.argv)
    res, ubl, extra = run(pos, a)
    out = pos[4]
    with open(out, "w") as f:
        json.dump(res, f, indent=1)
    # save ubar coefficients (exact binary strings via arb.str with full digits)
    def ex(c):
        m, e = c.mid().man_exp()
        return [str(m), str(e)]
    with open(out + ".ubar", "w") as f:
        json.dump({"ubar": [[ex(c) for c in row] for row in ubl], "r": ex(extra[2]) if extra else None,
                   "rho_u": res.get("rho_u_ex")}, f)
    print(json.dumps(res, indent=1))
    ok = res.get("NK_ok") and res.get("claim_holds", False)
    sys.exit(0 if ok else 1)
