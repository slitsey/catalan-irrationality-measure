# Ancillary files

Scripts and saved outputs for the computations of the paper
"The Feigenbaum fixed point at the ends of its parameters".
They are deposited with the paper, and they are available in the folder
`paper-two-ends/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

All scripts but one check steps of proofs; that one gives numerical
values that no proof uses.

- `det_rational.py`: the exact rational evaluation of two fractions in the
  proof of Lemma A.2 in Appendix A (the determinant of the two limiting
  modes), part of the proof of Proposition 4.4 and hence of Theorem 4
  (differential independence of delta and alpha near order one).
- `stokes.py`, with the witnesses `center.json` and `inverse-orbit.json`: the
  integer inequalities of Appendix F, Sections F.1-F.3 (the constrained
  limiting return, the two responses and the horn coefficient, summarized
  in the table of Section 8.6), part of the proof of Theorem 22 (the first
  singularity of the Borel transforms of q, 1/q and delta). `orbit.py`
  regenerates `inverse-orbit.json` from `center.json`.
- `match.py`, `horn.py`, `spectrum.py` and `controls.py`, with the witness
  `jets.json`: the integer inequalities of Appendix F, Section F.4
  (Proposition F.7 and Lemma F.8: the matching jets in the order and the
  clock forcing, the horn coefficient and its order derivative, the
  spectral jets, and the rational sign margins), part of the proof of
  Theorem 22(3) (the values B_q(0) < 0, B_{1/q}(0) > 0, B_delta(0) > 0) and
  of inequality (8.24) used for Theorem 25. They use the arithmetic of
  `stokes.py`. `make_jets.py` regenerates `jets.json` from `center.json`;
  with `--check` it compares instead of writing.
- `strip_input.py`, `strip_mode.py` and `strip_controls.py`, with the
  witnesses `vector.json` and `testpolys.json` and the base entry of
  `jets.json`: the integer inequalities of Appendix F, Section F.5
  (Lemma F.9: the marked input and the nonzero projection; Lemma F.10: the
  repelling clock, the residual and the nonzero moment), and the rational
  margins of (8.24) and of the gamma moment, part of the proof of
  Proposition 8.13 and Theorem 25 (the vertical singularities of the
  Borel transform of delta and its singular lattice).
- `wholeline.py`: the exact integer search of Appendix D (Proposition D.1:
  no unit mode at any doubling Epstein solution of order d >= 2), part of
  the proof of Theorem 18 (uniqueness and regularity at every order). It
  also repeats the exact rational comparisons of Appendix C.
- `quadratic_bounds.py`: the exact rational comparisons of Appendix C
  (Lemmas C.1 and C.2 and Proposition C.3: no unit mode up to order two,
  used in Theorem 18).
- `period_bounds.py`: the exact rational comparisons of Appendix B
  (Lemmas B.1 and B.3, in the proof of Proposition 6.2: lower bounds for the
  radii at small periods).
- `smallperiods/`: the computer-assisted proofs of Theorem 14 (the exact
  radii at periods three and four, and the lower bound and real continuation
  at period two) and of Proposition B.7 (the local folds of the split
  system at period two), in Appendix B. The scripts check, in Arb ball
  arithmetic through python-flint, every inequality stated in those proofs,
  on exact decimal data: `data0.txt`, `data1.txt`, `data2.txt` (the disk
  predictors for periods two, three and four), and `base-tip.txt`,
  `tip-series.txt`, `base-spec.txt`, `spec-series.txt` (the base data and
  predictors of the split shape and spectral systems). `replay.py` runs them
  all; see the table below. `chart.py` (the centered chart and its spectral
  system), `center.py` and `probe.py` (series helpers), and `balltip.py`,
  `refinetip.py` and `tipspec.py` (the split equations, their multipliers
  and the directional difference) are modules imported by the checks.
- `cel_resonance.py`: exact arithmetic in the number field Q(lambda_sharp)
  in the proof of Proposition 3.6 (continuation around order one): the
  values psi(1), m(N_2) and e(N_11) at the auxiliary resonance are nonzero.
- `first_order_values.py`: numerical values of the first-order coefficients
  q_1 and delta_1 of Theorem 6, stated in Remark 5.7 as numerical values; no
  proof uses them.

Outside the folder `smallperiods`, no script uses interval arithmetic: the
proof scripts use exact integer or rational arithmetic; floating-point
numbers they print serve only for orientation, and floating-point solves only
produce the witnesses, whose accuracy no inference uses. The scripts in
`smallperiods` use Arb balls (python-flint) on exact decimal and dyadic data;
there floating-point linear algebra only proposes candidate inverses, which
are converted to exact dyadics and checked by ball multiplication.

## Requirements

- Python 3 (run here with Python 3.13.2).
- `det_rational.py`, `quadratic_bounds.py`, `period_bounds.py`,
  `cel_resonance.py`, `wholeline.py`, `strip_input.py`, `strip_mode.py` and
  `strip_controls.py` use only the Python standard library.
- `stokes.py`, `orbit.py`, `match.py`, `horn.py`, `spectrum.py`,
  `controls.py` and `make_jets.py` need python-flint and mpmath (run here
  with python-flint 0.9.0 and mpmath 1.4.1). `first_order_values.py`
  needs python-flint. `first_order_values.py` uses Arb
  balls only as high-precision floating-point numbers (midpoints), so it
  certifies nothing.
- The scripts in `smallperiods` need python-flint and NumPy (run here with
  python-flint 0.9.0 and NumPy 2.2.4). Set `OPENBLAS_NUM_THREADS=1` for
  reproducible candidate inverses; `replay.py` does this.

If python-flint or mpmath is not installed, set the environment variable
`ANC_PYLIBS` to a folder that holds them; the scripts then put that folder
first on their import path. The scripts read their witnesses from the
current folder. `orbit.py` overwrites `inverse-orbit.json`, and `make_jets.py`
without `--check` overwrites `jets.json`, so run them in a scratch copy. The
other scripts write no file; each prints to standard output. In
`smallperiods`, `chart.py`, `refinetip.py` and `tipspec.py` run as programs
regenerate predictor files and overwrite them; the checks never run them in
that mode, so use a scratch copy if regenerating, and revalidate any new
predictor.

## Running

Run from this folder, for example

    python -I -B stokes.py > stokes.out

and compare with the saved `.out` file. Apart from elapsed times, the output
is deterministic. Each proof script stops with an `AssertionError` if a check
fails, so an output ending in `PASS` means that all checks passed.
`wholeline.py` accepts one optional argument, `tables`, `low` or `high`,
which runs one of its three parts; without an argument it runs all three, and
all three are required. Running times are wall times on an Intel Core Ultra 7
155H under Windows 11.

In `smallperiods` run `python -I -B replay.py` (or `replay.py core`,
`replay.py local`, `replay.py scalar`) from that folder; it runs each check
with the arguments listed below and stops at the first nonzero exit code.
There a zero exit code means that the assertions in the script passed; the
printed bounds are then compared with the inequalities stated in the paper,
where each is cited with its script and output file. The outputs record
elapsed times and the progress over the nodes.

## Contents

| paper location | script | arithmetic | output | time |
|---|---|---|---|---|
| Lemma A.2 (proof), Appendix A | `det_rational.py`: forms the moments m_0, ..., m_19 of the limiting law by (A.2) in increasing order, the coefficients a_j = (-1)^floor(j/2) b_j / j! (j = 0, ..., 19), and evaluates P_1(11/7) and P_{-1}(33/7) by Horner's rule; asserts the displayed fractions n_+/d_+ and n_-/d_-, P_1(11/7) > 2, P_{-1}(33/7) - P_1(11/7) > 1, 30 * 5^20/20! < 1/500 and 31 * 3/1260 + 1/500 < 1/12 | exact rational | `det_rational.out` (ends `PASS`) | < 1 s |
| Appendix F (Sections F.1-F.3), proof of Theorem 22 | `stokes.py`: reads the polynomial witnesses as integer numerators over 2^384 and checks with integers every inequality stated in Sections F.1-F.3 (constants, orbit and derivative bounds, the finite Jacobian and its inverse, the interpolation bounds, the root bounds, the two response vectors, the inverse-orbit tests and the horn-coefficient enclosure) | exact integer | `stokes.out` (ends `PASS all integer inequalities`) | 36 s |
| Appendix F (Section F.4, matching jets), Proposition F.7 | `match.py`: the dyadic defects of the four matching slots with spatial cutoff 132, the map tails, orbit arguments and derivative products, and the trial coefficients of the table in Section F.4 | exact integer | `match.out` (ends `PASS matching`) | 26 s |
| Appendix F (Section F.4, horn coefficient), Proposition F.7 | `horn.py`: the sixteen inverse chains and the control at height -2.5, their defects, positions, derivative floors and prefix products, the repelling velocity and the two Fourier averages | exact integer | `horn.out` (ends `PASS orbit defects and first Fourier sums`) | 18 s |
| Appendix F (Section F.4, spectral jet), Proposition F.7 | `spectrum.py`: the whole residual polynomials of the eigenvalue problem in the four slots, by Laurent coefficients up to input degree 550 and the monomial tail at radius 1/2 | exact integer | `spectrum.out` (ends `PASS both spectral jets`) | 13 s |
| Appendix F (Section F.4, signs), Proposition F.7 | `controls.py`: the rational intervals for L_1, gamma_2, I_q, N_q, I_delta, N_delta and the reciprocal margin, and finite controls of the run identity (8.18) | exact rational | `controls.out` (ends `PASS ...`) | < 1 s |
| Appendix F (Section F.4), regeneration only | `make_jets.py --check`: regenerates the trial jets from `center.json` and compares with `jets.json` | floating point (witness only) | (prints `PASS regenerated trial agrees with jets.json`) | 150 s |
| Appendix F (Section F.5), Lemma F.9 | `strip_input.py`: the limiting return polynomial, the trial vector, the 22 words, the induced residual and the disk bounds | exact integer | `strip_input.out` (ends `PASS induced spectral polynomial`) | 4 s |
| Appendix F (Section F.5), Lemma F.10 | `strip_mode.py`: the two radii, the enlargement to radius .40, the clock defect, the spatial residual and the signed odd moments | exact integer | `strip_mode.out` (ends `PASS repelling polynomials`) | 7 s |
| Section 8.8, (8.24); Lemma F.10 | `strip_controls.py`: the margin of (8.24), the gamma-moment margin, the mixed inversion formula (8.26) and its degenerate controls | exact rational and 60-digit decimal (diagnostic lines) | `strip_controls.out` (ends `PASS ...`) | < 1 s |
| Appendix D (Proposition D.1; Theorem 18) | `wholeline.py`: the starting and distortion tables, the 22 closed bands from order 4 (348872 boxes visited, 40406 accepted, largest cost 0.9998933706) and the shifted Green-function search on [2,4] (118405 boxes visited, 21090 accepted, largest cost 0.9998706865), with directed integer rounding in units 10^-10 | exact integer | `wholeline.out` (contains `PASS 22 closed bands` and the two search summaries) | 6 min |
| Appendix C (Lemmas C.1, C.2, Proposition C.3; Theorem 18) | `quadratic_bounds.py` | exact rational | `quadratic_bounds.out` (ends `PASS`) | < 1 s |
| Appendix B (Lemmas B.1, B.3; Proposition 6.2) | `period_bounds.py` | exact rational | `period_bounds.out` (each group `PASS`) | < 1 s |
| Proposition 3.6 (proof), Section 3.5 | `cel_resonance.py`: checks that P(l) = l^4 + 2l^3 + l^2 - 2l - 1 is irreducible and is the polynomial of lambda_sharp, the triangular action of T on t^j and the eigenvector psi; expands T_{c,0}(gbar + s psi + varsigma) to second order directly from (3.4)-(3.5); evaluates m and e by the moment recurrence; asserts that psi(1), m(N_2) and e(N_11) are nonzero in Q[l]/(P) | exact rational (number field) | `cel_resonance.out` (ends `PASS`) | < 1 s |
| Theorem 14 (proof), Appendix B (defects) | `smallperiods/bounds.py m 1024 1 128` for m = 0, 1, 2 and `bounds.py m 2048 1.08 64` for m = 1, 2: input norms and defects of the shape and spectral systems at the roots of unity, with spatial tails | Arb balls | `unit0.out`, `unit1.out`, `unit2.out`, `outer1.out`, `outer2.out` | 3 min each (unit), 1 min each (outer) |
| Theorem 14 (proof), Appendix B (transfer, multipliers) | `smallperiods/transfer.py`, `smallperiods/extra.py`: angular-derivative transfer of the input bounds to the circle of radius 1.08, coefficient totals and scalar margins; second-radius tails and multiplier bounds on the 640 nodes | Arb balls | `transfer.out`, `extra.out` | < 1 min |
| Theorem 14 (proof), Appendix B (inverse on the disk) | `smallperiods/inverse.py 48 36 m 640 96` for m = 0, 1, 2: finite derivative, dyadic candidate inverses, products, outgoing blocks and the interval discrete Fourier transform of the candidates | Arb balls | `inverse0.out`, `inverse1.out`, `inverse2.out` | 5 min each |
| Theorem 14 (proof), Appendix B (folds; period two) | `smallperiods/fold.py`: the brackets, signed slopes, critical values, coefficient test and X-derivative; `smallperiods/real0.py`: the shared shape rows, the squared-modulus comparisons and the real derivative test at period two | Arb balls | `fold.out` (ends `PASS 2`), `real0.out` (ends `PASS period two`) | < 1 min |
| Proposition B.7 (proof) | `smallperiods/tipinverse.py 164 410`, `tipcheck.py 680 1510`, `gluetip.py`, `specinverse.py 164 430`, `speccheck.py 1140`: inverse at the base point, predictor defect and critical-point test, gluing, spectral inverse and spectral residual of the split system | Arb balls | `tipinverse.out`, `tipcheck.out`, `gluetip.out`, `specinverse.out`, `speccheck.out` | 1-3 min each |
| Theorem 14 and Proposition B.7 (scalar steps) | `smallperiods/scalar_bounds.py`: the scalar inequalities of both proofs (Lemma B.6 margins, Neumann and contraction constants, tail sums) | Arb balls | `scalar_bounds.out` (ends `PASS scalar arithmetic`) | < 1 s |
| Remark 5.7 (after Theorem 6), equation (5.10) | `first_order_values.py`: continues the doubling fixed point from d = 2 to the thirteen orders d = 400/j, j = 4, ..., 16, by Chebyshev collocation and Newton's method in the signed-root form, and extrapolates polynomially in 1/d; the paper states q = 0.03338106, q_1 = 0.521961, delta_inf = 29.57630, delta_1 = -470.39 | 512-bit floating point (python-flint midpoints) | `first_order_values.out` | 75 s |

## Notes

- The equation, lemma and theorem numbers above are those of the paper's
  current version.
- In `first_order_values.py` the check at d = 2 against Feigenbaum's
  constants (alpha = -2.502907875095892822283902873218...,
  delta = 4.669201609102990671853203820466...) is asserted to 25 digits.
