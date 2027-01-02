# Ancillary files

Scripts and saved outputs for the computer-assisted steps of the paper
"Convergent subsequences of diagonal Padé approximants in the unit disk".
The scripts and saved outputs accompany the manuscript in `anc/`. From that
directory run `python -I <script>.py` and compare stdout with the
corresponding `.out` file.

Three results use finite inequalities verified by computer: Theorem 5 (an
interval of failure near the angle 1/12, proved in Subsection 3.7),
Theorem 8 (Lubinsky's angle, Subsection 4.3) and Theorem 20(a) (one common
pair of consecutive indices on the disk of radius 1/8, Subsection 6.3). The
paper states each inequality where it is used, and Subsection 1.6 lists them. For
Theorems 5 and 8 there is a script in exact rational arithmetic and a second
script, written separately, in ball arithmetic. For Theorem 20(a) the single
inequality is a finite recursion over 31 listed split points, checked in exact
rational arithmetic. All other numerical inequalities of the paper are checked
in the text.

## Requirements

- Python 3 (run here with Python 3.13.2).
- python-flint (Arb ball arithmetic and exact rational arithmetic; run here
  with python-flint 0.9.0).
  `radius_rational.py` needs only the Python standard library.

If python-flint is not installed, set the environment variable `ANC_PYLIBS`
to a folder that holds it; each script then puts that folder first on its
import path. No script reads or writes any other file.

## Running

Run from this folder, for example

    python -I r5_rational.py > r5_rational.out

and compare with the saved `.out` file. Output is deterministic. Each script
stops with an `AssertionError` if any inequality fails, so a complete output
ending in the final line listed below means that every inequality passed.
Running times are wall times on an Intel Core Ultra 7 155H under Windows 11.

## Contents

"Ball" means interval arithmetic with outward rounding (Arb, through
python-flint); "rational" means exact rational arithmetic, with Gaussian
rationals for complex numbers and every modulus bounded from above by a
rational number.

| paper location | script | what it checks | arithmetic | command | output | time |
|---|---|---|---|---|---|---|
| Theorem 5 (Subsection 3.7): coefficient table, table of disks, Taylor sums < 500 and < 110, product bound on |u| = 17/20, eigenvalue gap and the constants of the continuation step | `r5_ball.py` | the coefficients of L_11 and 2 L_21 in Q(sqrt 3, i); at the five centers: residual 1e5 \|L_21\|_1 < 1, derivative components > 6, 5, 2, 3, 10, Re L_11 < 1/20 or > 19/20, moduli ranges and disjointness; Taylor sums 476.28... and 109.96...; 3(0.33)^2(0.04)^2(0.66) > 3e-4; coefficient sums < 31, 50, 144, 32; (1 - 4 r^12)^(1/2) > 0.64 | ball, 256 | `python -I r5_ball.py` | `r5_ball.out` (ends `PASS periodic coefficient, contour and gap checks`) | 0.2 s |
| same | `r5_rational.py` | the same inequalities in Q(sqrt 3, i) with sqrt 3 bracketed by 1732050807/1e9 and 1732050808/1e9, the five Rouche disks, the two sheets, the gap and the angular margin; in addition 65 finite contact, leading coefficient and reversal checks on a sample drifting fraction | rational | `python -I r5_rational.py` | `r5_rational.out` (ends `PASS 65 finite contact, leading coefficient and reversal checks`) | 0.6 s |
| Theorem 8 (Subsection 4.3), Steps 1-5 | `lubinsky_rational.py` | the rational enclosure of q by w (trigonometric bounds); the sums < 1.31 and Sigma < 14; the tail 2.72^14 (r/s)^41/(1 - r/s) < 4e-6; \|d_j\| < 10 for the rounded coefficients; Graeffe coefficient norms below 41.81, 12.70, 14.86, 67.55, 2166.51 (paper: 42, 13, 15, 68, 2170) and \|[x^2] f_4\| > 1290; fourth error E_4 < 90 (paper: < 100); at both centers \|p(c)\| < 1e-5, \|p'(c)\| > 1.3 and the bound 2000 on the p'' sum | rational | `python -I lubinsky_rational.py` | `lubinsky_rational.out` (ends `PASS`) | 0.4 s |
| same | `lubinsky_ball.py` | the same inequalities, with q enclosed in balls; prints the analytic log bound 13.0019 (paper: < 14) and the fourth Graeffe error 85.67 (paper: E_4 < 100) | ball, 256 | `python -I lubinsky_ball.py` | `lubinsky_ball.out` (ends with the line `Lubinsky analytic log bound ...`) | 0.3 s |
| Theorem 20(a) (Subsection 6.3): inequality (6.22) and the five inequalities (6.17) | `radius_rational.py` | the recursion C(1, 1.82) < 1.051 over the 31 listed cuts, with each logarithm enclosed by a truncated series and a tail bound below 1e-12 plus an allowance 1e-9; the margins of D_0 + 2 log beta - 4.09, D_0 - kappa - A_* - 1.051 - xE, x kappa - E - A_*, x h - u and 2 log 8 - h - u; then 486 exact controls of the weighted product inequality (a sanity check, not used in the proof) | rational | `python -I radius_rational.py` | `radius_rational.out` (ends `486 weighted product controls passed`) | 0.1 s |
