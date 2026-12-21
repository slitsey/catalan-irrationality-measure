# Ancillary files

Scripts and saved outputs for the computer-assisted parts of the paper
"How many renormalization levels determine the Feigenbaum fixed point".
They are deposited with the paper, and they are available in the folder
`paper-inverse/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

Every finite certified computation of the paper has a producing script and a
second script, written separately, that reruns it from Lanford's table, except
`seven_inputs.py` (Section 13), whose transport inequalities the paper also
derives by hand from its Table 2, and whose model computation is exact integer
arithmetic
(Lanford, Bull. AMS 6 (1982), Section 4, Remark 2 and Table 1). The second
scripts compute the centers afresh by Newton's method and certify each center
disk by its own Rouche comparison, except `sec2_arb.py`, which checks the
rational centers listed in Table 1 of the paper. The only numerical input is
Lanford's table and its error bound 5.5e-13 on |t| <= 2.

## Requirements

- Python 3 (run here with Python 3.13.2).
- python-flint (Arb ball arithmetic and exact rational arithmetic; run here
  with python-flint 0.9.0).
- mpmath (only for `reflection_mp75.py`; run here with mpmath 1.4.1,
  with gmpy2 2.3.2 present).

If the libraries are not installed, set the environment variable
`ANC_PYLIBS` to a folder that holds them; each script then puts that folder
first on its import path. No script reads or writes any other file.

## Running

Run from this folder, for example

    python -I sec2_rational.py > sec2_rational.out

and compare with the saved `.out` file. The commands are in the table below.
Output is deterministic: the saved `.out` files are the outputs of these
commands. Each script stops with an `AssertionError` (or, in
`rays.py`, possibly an `ArithmeticError`) if any inequality fails, so a
complete output ending in the final PASS line (or the final printed line
listed below) means that every inequality passed. Running times are wall
times on an Intel Core Ultra 7 155H under Windows 11, one process at a time.

## Contents

"Ball" means interval arithmetic with outward rounding (Arb, through
python-flint); "rational" means exact rational arithmetic. Precisions are
working precisions in bits.

| paper location | script | role | what it checks | arithmetic | command | output | time |
|---|---|---|---|---|---|---|---|
| Lemma 2.1, Sections 2.2-2.3; proof of Theorem 9, Section 10.5 (nontangential sequence) | `sec2_rational.py` | producer | Table 1 residuals (in units 1e-7: 3,3,7,12,6,7,14,6,1,12), rounded v_j, \|v_j\| > 1.04, phase \|Re V_j\| < \|Im V_j\|/4 and .020 < \|z_j - z_inf\| < .045 (j = 8, 9), tail sums 3.31e-7, 3.8e-9, 1e-10, errors 6e-7 and 6e-9, \|Q_* - Q_c\| < 6e-9, coefficient sums 4.29, 2.26, .66, Re p' < -.7, (Tbounds), Rouche margin, 1.003^16 1.02^2 < 1.10, Koenigs squared error < .49; nontangential scalar product (Theorem 9) < -.026 and length product < .076 | rational | `python -I sec2_rational.py` | `sec2_rational.out` (ends `PASS`) | < 1 s |
| same | `sec2_arb.py` | rerun | the same inequalities from a separate transcription of all 40 table entries; prints mu between 0.2576851 and 0.2587395 (paper: 0.25768 < mu < 0.25874) | ball, 160 | `python -I sec2_arb.py` | `sec2_arb.out` | < 1 s |
| Appendix A.1 (covering for Lemma 5.4, reflection, Section 5.4) | `reflection.py` | producer | beta disk, phase disks, endpoints, 100-piece covering (< 16 steps), 8 inverse steps + reflection + 8 forward steps end in the lower half of \|w\| < 1.79 | ball disks, 112, degree-9 p | `python -I reflection.py` | `reflection.out` (ends `reflection paths PASS`) | 1.8 s |
| same | `reflection_mp75.py` | first rerun | the same covering with Lanford's table through degree 25; 997 test disks, both phases; max modulus 1.70500554, max imaginary part -0.47527604 | 75-digit disks, not directed (mpmath) | `python -I reflection_mp75.py` | `reflection_mp75.out` | 70.3 s |
| same | `reflection_directed.py` | second rerun | directed version with dyadic centers: 997 disks, 2 phases, entry in at most 10 steps, max modulus < 1.705006, max imaginary part < -0.4752760 | ball disks, 256 | `python -I reflection_directed.py` | `reflection_directed.out` | 3.9 s |
| Appendix A.2: (Dinv), (C5); Lemma 11.3 (three-column lemma) constants | `sites_rational.py` | producer | coefficient norms .24, 1.261, .58, .761, 2.861, 3.385; 14 x 14 block truncated to multiples of 1e-9, exact inverse norm 6.75748 (< 6.758), low tail .00097 (< .001), high tail .02316 (< .024); centers of Q_*u, Q_*v, Q_*z with residuals < 6e-8, 252/635 < \|arg z\|/pi < 227/572; the constants 4.6, 21.7, 1.06, 62.7, 63.7, 102, 78 | rational | `python -I sites_rational.py` | `sites_rational.out` (ends `support constants PASS`) | < 1 s |
| Appendix A.2: (G4), substitutions for (C6), (sine1000); Appendix A.3: (census), (J1) (Theorem 10, Section 11.4) | `sites_census.py` | producer | (G4) bounds; \|S_*(t) - 1/2\| < .9, \|2f'(S)f(Qt)\| < 8, \|pi_*\| < 15, \|f\| < 2.2, \|f'\| < 2.27 at the centers; six coefficients of (J1) within .002, \|Im [w]l\| > 1.5; \|sin(l arg z)\| > 1e-5 (l < 1000); census over 24,650 pairs (k <= 25, k < m < 1000; m is written varpi in the paper) for all h, both parity tails, direct evaluation only for h <= 80 | ball, 128 | `python -I sites_census.py` | `sites_census.out` (ends `four-column range PASS 1000 24650`) | < 1 s |
| Appendices A.2 and A.3 (all of the above) | `sites_rerun.py` | rerun | centers of levels 1-4 by Newton and Rouche; (G4), (C5), (C6) substitutions; curvature moduli \|h_1\| ... \|h_4\| and the first log gap; (J1) with \|Im [w]l\| = 1.52446210 +- 4e-9; (Dinv) by exact elimination, inverse norm 6.7574757; minimum sine 0.0011359; census: 24,650 pairs, 1,172 direct checks, all h <= 8, minimum 8.0196e-7 | ball, 224; rational for (Dinv) | `python -I sites_rerun.py g4 velocity inverse census` | `sites_rerun.out` | < 1 s |
| Appendix A.4: center disks through level 24 (and 40) and the limit, (N3), periods, separation, (N5), 39 Stern-Brocot tests; Section 12.3.2 (Theorem 13, Part 1): log-concavity margins | `centers.py` | producer | residuals < 1e-13, derivative and table moduli, kappa in (3.8717, 3.8719), phase and cubic bounds, third angle within 8.3e-12 of 43903/110628, fourth angle test, separation table, values at levels 19, 20, rectangles (N5) for levels 16-24 and the integer test m <= 200, denominators > 1e5 at levels 3-40 and the limit, coefficients > .4 (N <= 5), ratio 1.05 (6 <= N <= 20), ratio 1.03 (triples) | ball, 160 | `python -I centers.py` | `centers.out` (ends `PASS: prefix coefficient and triple convolution comparisons`) | < 1 s |
| same | `centers_rerun.py` | rerun | the same, with centers of levels 1-40 and the limit computed afresh | ball, 256 | `python -I centers_rerun.py` | `centers_rerun.out` | < 1 s |
| Appendix A.5 (Theorem 11, Section 12.2): (R1), (R1b), (R3), (Rraw), the loop for (R5) | `fourlevels.py` | producer | varrho_43 = \|Y_4\|/\|Y_3\| in (.944, .9441), \|v\| < u < .49\|Y_4\|, C_* within .001 of 0.58961 - 0.14619i, the sine bounds, (R3), raw minor > 1e-8 over all 79,401 pairs (minimum 0.0011882687), the loop over 1 <= k <= 39 with 2,229,930 direct evaluations, all with h <= 14 | ball, 160 | `python -I fourlevels.py` | `fourlevels.out` (ends `PASS: corrected minors ...`) | 55.5 s |
| Appendix A.6 (for Lemma 12.3(i), Section 12.3.3): invariance of the disk D(0.12, 0.1), real-segment bounds, covering-disk step counts | `rays.py` | producer | invariance of {\|w - .12\| < .1}; \|p(1.69)\| < 1.21, .6 < p(.24) < .65; step counts 4, 6, ..., 20 at the odd indices 3, ..., 19 and 15 on the limiting tube; all disks of modulus below 1.69 | ball, 160 | `python -I rays.py` | `rays.out` (ends `PASS: odd radial continuation and the limiting tube`) | 2.1 s |
| Appendices A.5 and A.6 | `rays_fourlevels_rerun.py` | rerun | center disks, curvature and margin checks; Appendix A.6: invariance of D(0.12, 0.1) (0.0583 < .1), the same step counts, largest modulus 1.68453; Appendix A.5: varrho_43 = \|Y_4\|/\|Y_3\| = 0.94404984, C_* = 0.5896 - 0.1462i, (R3) enclosure (0.2906, 38.00007, 13.31), raw minor minimum 0.0011882687, 2,229,930 direct evaluations with largest h = 14 and minimum 0.00021774 | ball, 192 | `python -I rays_fourlevels_rerun.py` | `rays_fourlevels_rerun.out` | 56.3 s |
| Section 13.1 (display (13.1): Re C_*, Im C_*, \|C_*\|, L_*, Im(C_* conj L_*)), used in Appendix B; Remark 13.4 (model) | `seven_inputs.py` | producer (no separate rerun; see the note above) | on the center disks of Appendix A.4: C_* = 0.589609 - 0.146188i, L_* = -0.0833766 + 0.0570248i, Im(C_* conj L_*) = -0.0214337 (\|.\| > .01); \|Im T_N\| > .1 for even 4 <= N <= 40 and on the disk of radius 1e-10 about beta (covering N >= 41 by (N4)), smallest value above 0.1461 (not used in the paper; see the notes below); model with nodes 3, -1, -7 -+ 3i, 6 -+ 9i on powers {1,2,3,4,5,7,8}: node polynomial, rank 5, kernel x chi and x^2 chi, projected moving quadratic 8383644 | ball, 160; exact integers for the model | `python -I seven_inputs.py` | `seven_inputs.out` (ends `PASS: transport inequalities and the model of Remark 13.4`) | < 1 s |

## Notes on individual scripts

- `reflection_mp75.py` is high-precision disk arithmetic without directed
  rounding, as stated in the paper. The directed rerun is
  `reflection_directed.py`.
- The checks of (G4) and of the substitutions for (C6) in `sites_census.py`
  and `sites_rerun.py`, the bound 1.69 in `rays.py` and
  `rays_fourlevels_rerun.py`, the bounds on mu in `sec2_arb.py`, the nontangential
  inequalities (proof of Theorem 9) in `sec2_rational.py` and `sec2_arb.py`, and the constants of
  the three-column lemma in `sites_rational.py` were added when the files were
  assembled for deposit, so that each script asserts the numbers the paper
  states. In the original computation these numbers were derived by hand from
  the same enclosures.
- `sites_rational.py` also asserts the bounds 63 and 1.51 of an earlier form
  of the three-column argument. The paper does not use them.
- `seven_inputs.py` also asserts |Im T_N| > .1 for every even N >= 4 and
  prints the smallest lower endpoint rounded downward (above 0.1461). The
  paper does not use this check.
- `rays_fourlevels_rerun.py --rays-only` stops after the Appendix A.6 part.
