# Ancillary files

Computer-assisted part of the paper "Hypertranscendence of the
Feigenbaum fixed point". The ancillary files include `continuation.py`
and its saved output.

Only Proposition 8.5 (Section 8.4: continuation of the quadratic
free-scale germ to the physical fixed point) is computer-assisted. No
theorem of the paper depends on it. The only numerical input is Lanford's
table and its error bounds (Lanford, Bull. AMS 6 (1982), Section 4,
Remark 2 and Table 1, pp. 431-432).

## Requirements

- Python 3 (run here with Python 3.13.2). Only the standard library is
  used: `fractions` and `math`.

No third-party library is needed. The script imports no other module
and reads or writes no file.

## Running

Run from this folder:

    python -I continuation.py > continuation.out

and compare with the saved `continuation.out`. The output is
deterministic. The script stops with an `AssertionError` if any
inequality fails, so a complete output ending in the line `PASS` means
that every inequality passed. The running time is a wall time on an
Intel Core Ultra 7 155H under Windows 11.

## Contents

"Exact" means exact integer and rational arithmetic. Elements of the
Wiener algebra are stored as polynomials with coefficients in
2^-90 Z (degree at most 39 in w = 5a/2 and 32 in v = (t-1)/3) together
with an absolute bound for the norm of everything omitted or rounded.

| paper location | script | what it checks | arithmetic | command | output | time |
|---|---|---|---|---|---|---|
| Section 8.4, Proposition 8.5: (C1)-(C4), the scalar bounds of "The ball", Steps 1-5 of the proof | `continuation.py` | Taylor coefficients of f(t;2,a) and E(2,a) through a^28 by the recursion of Proposition 8.1 (E = 1/2 - 3a/8 + 7a^2/16 - 31a^3/64 + ..., f(0) = 1, f(1) = -a, spatial degree bound, the order bound of Lemma 11.1); (C1) residual 1.2918e-5 < 1.292e-5; (C2) norms of the numerical block Lambda_24 (polynomial centers of the column enclosures, output degrees 2-24; enclosure errors and discarded rows and columns counted in Lambda - Lambda_24) 2.2294 < 2.230, 0.48235 < 0.4824, 0.03487 < 0.0349, giving 0.63905 < 0.640, and from the printed bounds 0.4824 + 2(2.230)(0.0349) + 0.0349^2 = 0.63927201 < 0.640 and 2.230 + 0.0349 < 2.265; (C3) 1/k_0, y_0, beta_0, zeta_0 bounds and the two majorant sums at s = 0.749, 0.826; scalar bounds on the ball r = 1/5000: 1.555, 0.072, 0.025, 7.52, 8.09, 7.1, 7.9, 2.1, 2.7, 1.36, 0.53, 2.030, 1.85, 1.96, second derivative 132.21 < 133, contraction 0.7259 < 0.727, displacement 4.218e-5 < 5.46e-5, scalar norm 0.7775 < 0.778; (C4) Lanford bracket (0.39953528036, 0.39953528070), distance 1.6554e-5 < 1.66e-5, k_0 in (-1.252, -1.251) and k_0' in (-0.60, -0.1) on J, Cauchy bound 0.0479 < 0.049, endpoint distances, Taylor sections at N = 15000 | exact | `python -I continuation.py` | `continuation.out` (ends `PASS`) | 2.1 s |
