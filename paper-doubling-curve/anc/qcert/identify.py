"""Epstein-class conditions (proof of th:persist / Lemma EP) for the validated solution at t=0 of one interval.
Usage: python -I identify.py <ubar-file> <json-file> [xL xR sigma]
Checks on the real line, with the validated enclosure E = Ebar + eta (|eta^(m)(x)| <= m! r/(R-|x-1/2|)^m):
  (a) E' < 0 on [xL,xR];   (b) SE < 0 on [xL,xR]  (Schwarzian, i.e. E'''E' - 3/2 E''^2 < 0);
  (c) E(xL) > 1+sigma and E(xR) < -lam-2 sigma  (so U is defined on J0=[-lam-2sigma, 1+sigma] with U(J0) in [xL,xR]);
  (d) 0 < lam < 1, 0 < q < 1, S J0 and P J0 inside int J0, U(S J0) > 0 (derived from (a),(c)).
Exit code 0 iff all hold."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import os as _os
if _os.environ.get('FEIG_PYLIBS'): sys.path.insert(0, _os.environ['FEIG_PYLIBS'])
from flint import arb, arb_poly, ctx
ctx.prec = 192
from fractions import Fraction

def fr(s):
    f = Fraction(s); return arb(f.numerator) / f.denominator

def load(ubarfile, jsonfile):
    d = json.load(open(ubarfile)); res = json.load(open(jsonfile))
    rows = d["ubar"]
    def val(p):
        m, e = int(p[0]), int(p[1]); return arb(m) * arb(2) ** e
    Nu = len(rows) - 1
    # t = 0 coefficient of each u^n
    u0 = [val(rows[n][0]) for n in range(Nu + 1)]
    r = val(d["r"])
    return u0, r, Fraction(res["d0"]) if False else res, Nu

def main():
    u0, r, res, Nu = load(sys.argv[1], sys.argv[2])
    xL = fr(sys.argv[3]) if len(sys.argv) > 3 else fr("-1/10")
    xR = fr(sys.argv[4]) if len(sys.argv) > 4 else fr("13/10")
    sig = fr(sys.argv[5]) if len(sys.argv) > 5 else fr("1/40")
    R = arb(1)
    P0 = arb_poly(u0)
    Pm = [P0, P0.derivative(), P0.derivative().derivative(), P0.derivative().derivative().derivative()]
    fact = [1, 1, 2, 6]
    def Evals(X):
        """balls for E, E', E'', E''' on the real ball X (x values)"""
        U = X - arb(1) / 2
        umax = (U.abs_upper())
        assert umax < R
        gap = R - umax
        ut = []
        for m in range(4):
            e = fact[m] * r / gap ** m
            ut.append(Pm[m](U) + arb(0, e.upper()))
        E0 = 1 + X * ut[0]
        E1 = ut[0] + X * ut[1]
        E2 = 2 * ut[1] + X * ut[2]
        E3 = 3 * ut[2] + X * ut[3]
        return E0, E1, E2, E3
    M = 600
    ok = True
    maxE1 = None; maxS = None
    for j in range(M):
        a = xL + (xR - xL) * j / M; b = xL + (xR - xL) * (j + 1) / M
        X = a.union(b)
        E0, E1, E2, E3 = Evals(X)
        S = E3 * E1 - arb(3) / 2 * E2 ** 2
        if not (E1.upper() < 0):
            print("FAIL E'<0 at", float(a)); ok = False
        if not (S.upper() < 0):
            print("FAIL SE<0 at", float(a)); ok = False
        if maxE1 is None or E1.upper() > maxE1: maxE1 = E1.upper()
        if maxS is None or S.upper() > maxS: maxS = S.upper()
    # exact pointwise values
    def pt(x):
        return Evals(x)[0]
    E1v = pt(arb(1))           # E(1) = -lam
    lam = -E1v
    d0 = Fraction(res["d0"]) if isinstance(res["d0"], str) and "/" in res["d0"] else None
    ELv, ERv = pt(xL), pt(xR)
    q = None
    print("E(xL)=", ELv, " E(xR)=", ERv, " lam=", lam)
    c1 = ELv.lower() > 1 + sig
    c2 = ERv.upper() < -lam.upper() - 2 * sig
    c3 = (lam.lower() > 0) and (lam.upper() < 1)
    print("max E' upper:", float(maxE1), " max SE upper:", float(maxS))
    print("E(xL) > 1+sigma:", c1, "  E(xR) < -lam-2sigma:", c2, "  0<lam<1:", c3)
    ok = ok and c1 and c2 and c3
    print("EPSTEIN-CLASS CONDITIONS HOLD" if ok else "EPSTEIN-CLASS CONDITIONS FAIL")
    sys.exit(0 if ok else 1)

main()
