"""Assemble the nine interval certificates: cover, containment at shared endpoints (R8), enclosure of d*,
end signs of L'.  Usage: python -I assemble.py <outdir>   (reads i1..i9 .json/.json.ubar)   exit 0 iff all hold."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import os as _os
if _os.environ.get('FEIG_PYLIBS'): sys.path.insert(0, _os.environ['FEIG_PYLIBS'])
from flint import arb, arb_poly, ctx
ctx.prec = 192
from fractions import Fraction

def fr(s):
    f = Fraction(s); return arb(f.numerator) / f.denominator
def val(p):
    return arb(int(p[0])) * arb(2) ** int(p[1])

def loadint(out, i):
    res = json.load(open(os.path.join(out, "v%d.json" % i)))
    d = json.load(open(os.path.join(out, "v%d.json.ubar" % i)))
    rows = [[val(p) for p in row] for row in d["ubar"]]
    r = val(d["r"])
    rho = val(d["rho_u"]) if d.get("rho_u") else None
    return res, rows, r, rho

def tpoly_lam(rows):
    KT = len(rows[0])
    coef = [arb(0)] * KT
    for n, row in enumerate(rows):
        for k in range(KT):
            coef[k] = coef[k] + row[k] * (arb(1) / 2) ** n
    coef = [-c for c in coef]
    coef[0] = coef[0] - 1
    return arb_poly(coef)

def Lq(lamp, d0, r, tau, h, T):
    """enclosures (L', L'', Lnn) for t in ball T, |t| <= h inside the disc tau."""
    d1 = tau - h
    e0, e1, e2 = r, r / d1, 2 * r / d1 ** 2
    l0 = lamp(T) + arb(0, e0.upper()); l1 = lamp.derivative()(T) + arb(0, e1.upper())
    l2 = lamp.derivative().derivative()(T) + arb(0, e2.upper())
    d = d0 + T
    Lp = -l0.log() - d * l1 / l0
    Lpp = -2 * l1 / l0 - d * (l2 / l0 - (l1 / l0) ** 2)
    return Lp, Lpp, d ** 2 * (2 * d * Lp + d ** 2 * Lpp), l0

def main():
    out = sys.argv[1]
    ok = True
    data = []
    for i in range(1, 10):
        res, rows, r, rho = loadint(out, i)
        d0 = fr(res["d0"].replace("[", "").split(" ")[0]) if False else None
        data.append((res, rows, r, rho))
    d0s = [fr(s) for s in ["7/5", "3/2", "8/5", "17/10", "9/5", "19/10", "2", "21/10", "11/5"]]
    h = fr("1/20"); tau = fr("1/10")
    # cover
    F = [Fraction(x) for x in ["7/5", "3/2", "8/5", "17/10", "9/5", "19/10", "2", "21/10", "11/5"]]
    assert F[0] - Fraction(1, 20) == Fraction(27, 20) and F[-1] + Fraction(1, 20) == Fraction(9, 4)
    for i in range(8):
        assert F[i] + Fraction(1, 20) == F[i + 1] - Fraction(1, 20)
    print("cover [27/20, 9/4] by 9 intervals, centres 7/5 + j/10, half-width 1/20, disc radius tau=1/10")
    # per-interval claims
    for i, (res, rows, r, rho) in enumerate(data):
        good = res["NK_ok"] and res["claim_holds"] and rho is not None
        ok = ok and good
        print("i%d d0=%s NK_ok=%s r=%.3e Z=%.3f rho_u=%s Lnn_lower=%.4f L'range=[%.4f,%.4f]" % (
            i + 1, float(d0s[i]), res["NK_ok"], res["r"], res["Z"], res.get("rho_u"), res["Lnn_lower_min"],
            res["Lp_range"][0], res["Lp_range"][1]))
    # containment at endpoints (R8): E_i*(d_b) lies in the uniqueness ball of interval i+1
    for i in range(8):
        ri, rows_i = data[i][2], data[i][1]
        rj, rows_j, rho_j = data[i + 1][2], data[i + 1][1], data[i + 1][3]
        D = arb(0)
        for n in range(len(rows_i)):
            a = sum((rows_i[n][k] * h ** k for k in range(len(rows_i[n]))), arb(0))
            b = sum((rows_j[n][k] * (-h) ** k for k in range(len(rows_j[n]))), arb(0))
            D += (a - b).abs_upper()   # R = 1
        cont = (D + ri) <= rho_j
        ok = ok and bool(cont)
        print("boundary %d/%d: ||Ebar_i(+h) - Ebar_{i+1}(-h)||_R = %.3e, + r_i = %.3e <= rho_u(i+1) = %.1e : %s" % (
            i + 1, i + 2, float(D), float(D + ri), float(rho_j), bool(cont)))
    # d*: find sign change of L' using fine subintervals
    lamps = [tpoly_lam(rows) for (_, rows, _, _) in data]
    zero_int = None
    allneg_before = True
    signs = []
    m = 400
    for i, (res, rows, r, rho) in enumerate(data):
        for j in range(m):
            lo = -h + 2 * h * j / m; hi = -h + 2 * h * (j + 1) / m
            Lp, Lpp, Lnn, l0 = Lq(lamps[i], d0s[i], r, tau, h, lo.union(hi))
            if Lp.upper() < 0: s = -1
            elif Lp.lower() > 0: s = 1
            else: s = 0
            signs.append((float(d0s[i] + lo), float(d0s[i] + hi), s))
            if not (Lnn.lower() > 0):
                ok = False; print("Lnn not positive on", i, j)
    # check pattern: -1...-1, 0...0, +1...+1
    pat = [s for (_, _, s) in signs]
    first0 = pat.index(0) if 0 in pat else None
    last0 = len(pat) - 1 - pat[::-1].index(0) if 0 in pat else None
    print("L' sign pattern: first undecided piece", first0, "last", last0, "of", len(pat))
    assert all(s == -1 for s in pat[:first0]) and all(s == 1 for s in pat[last0 + 1:]) and all(s == 0 for s in pat[first0:last0 + 1])
    dlo, dhi = signs[first0][0], signs[last0][1]
    print("d* enclosed in [%.6f, %.6f] (L'<0 before, L'>0 after, certified)" % (dlo, dhi))
    print("L' at 27/20 is negative:", pat[0] == -1, "; L' at 9/4 positive:", pat[-1] == 1)
    # lambda enclosure at d*
    i0 = [k for k in range(9) if float(d0s[k] - h) <= dlo <= float(d0s[k] + h)][0]
    res, rows, r, rho = data[i0]
    t0 = fr(repr(dlo)) - d0s[i0]; t1 = fr(repr(dhi)) - d0s[i0]
    T = t0.union(t1)
    lam = lamps[i0](T) + arb(0, r.upper())
    print("lambda(d*) in", lam, " q(d*) = lam^d* in", lam ** (d0s[i0] + T))
    ok = ok and (pat[0] == -1) and (pat[-1] == 1)
    print("ASSEMBLY", "OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)

main()
