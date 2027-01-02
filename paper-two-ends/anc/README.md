# Ancillary files

Scripts and saved outputs for the computations of the paper
"The Feigenbaum fixed point at the ends of its parameters".
They are deposited with the paper, and they are available in the folder
`paper-two-ends/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

All scripts but one check steps of proofs; that one gives numerical
values that no proof uses.

- `cel_rows.py`: the ball-arithmetic verification of Computer-assisted
  Proposition 3.10 (the signs I > 0, M < 0, Q > 0 of the three rows at the
  resonances of even degree m <= 254), part of the proof of Proposition 3.9
  and hence of Theorem 4 (the branch points at every even resonance). The
  degrees m >= 256 are treated by hand in Appendix A.
- `periodtwo/`: the program of Computer-assisted Proposition C.10, part of
  the proof of Theorem 17(2) (the exact radii and the nearest singularities
  at period two). See the section "The program for period two" below.
- `det_rational.py`: the exact rational evaluation of two fractions in the
  proof of Lemma B.2 in Appendix B (the determinant of the two limiting
  modes), part of the proof of Proposition 4.4 and hence of Theorem 7
  (differential independence of delta and alpha near order one).
- `stokes.py`, with the witnesses `center.json` and `inverse-orbit.json`: the
  integer inequalities of Appendix E, Sections E.1-E.3 (the constrained
  limiting return, the two responses and the horn coefficient, summarized
  in the table of Section 7.6), part of the proof of Theorem 20 (the first
  singularity of the Borel transforms of q, 1/q and delta). `orbit.py`
  regenerates `inverse-orbit.json` from `center.json`.
- `match.py`, `horn.py`, `spectrum.py` and `controls.py`, with the witness
  `jets.json`: the integer inequalities of Appendix E, Section E.4
  (Proposition E.7 and Lemma E.8: the matching jets in the order and the
  clock forcing, the horn coefficient and its order derivative, the
  spectral jets, and the rational sign margins), part of the proof of
  Theorem 20(3) (the values B_q(0) < 0, B_{1/q}(0) > 0, B_delta(0) > 0) and
  of inequality (7.24) used for Theorem 23. They use the arithmetic of
  `stokes.py`. `make_jets.py` regenerates `jets.json` from `center.json`;
  with `--check` it compares instead of writing.
- `strip_input.py`, `strip_mode.py` and `strip_controls.py`, with the
  witnesses `vector.json` and `testpolys.json` and the base entry of
  `jets.json`: the integer inequalities of Appendix E, Section E.5
  (Lemma E.9: the marked input and the nonzero projection; Lemma E.10: the
  repelling clock, the residual and the nonzero moment), and the rational
  margins of (7.24) and of the gamma moment, part of the proof of
  Proposition 7.13 and Theorem 23 (the vertical singularities of the
  Borel transform of delta and its singular lattice).
- `period_bounds.py`: the exact rational comparisons of Appendix C
  (Lemmas C.1 and C.3, in the proof of Proposition 6.2: lower bounds for the
  radii at small periods).
- `smallperiods/`: the computer-assisted proofs of Theorem 17(1) (the exact
  radii at periods three and four), of the real continuation at period two
  in Theorem 17(2), and of Proposition C.7 (the folds of the split system at
  period two), in Appendix C. The scripts check, in Arb ball
  arithmetic through python-flint, every inequality stated in those proofs,
  on exact decimal data: `data0.txt`, `data1.txt`, `data2.txt` (the disk
  predictors for periods two, three and four), and `base-tip.txt`,
  `tip-series.txt`, `base-spec.txt`, `spec-series.txt` (the base data and
  predictors of the split shape and spectral systems). `replay.py` runs them
  all; see the table below. `chart.py` (the centered chart and its spectral
  system), `center.py` and `probe.py` (series helpers), and `balltip.py`,
  `refinetip.py` and `tipspec.py` (the split equations, their multipliers
  and the directional difference) are modules imported by the checks.
- `first_order_values.py`: numerical values of the first-order coefficients
  q_1 and delta_1 of Theorem 9, stated in Remark 5.7 as numerical values; no
  proof uses them.

Outside the folders `smallperiods` and `periodtwo` and the script
`cel_rows.py`, no script uses interval arithmetic: the
proof scripts use exact integer or rational arithmetic; floating-point
numbers they print serve only for orientation, and floating-point solves only
produce the witnesses, whose accuracy no inference uses. The scripts in
`smallperiods` use Arb balls (python-flint) on exact decimal and dyadic data;
there floating-point linear algebra only proposes candidate inverses, which
are converted to exact dyadics and checked by ball multiplication.

## Requirements

- Python 3 (run here with Python 3.13.2).
- `det_rational.py`, `period_bounds.py`, `strip_input.py`, `strip_mode.py`
  and `strip_controls.py` use only the Python standard library.
- `cel_rows.py` needs python-flint (run here with python-flint 0.9.0).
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
Running times are wall times on an Intel Core Ultra 7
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
| Lemma B.2 (proof), Appendix B | `det_rational.py`: forms the moments m_0, ..., m_19 of the limiting law by (B.2) in increasing order, the coefficients a_j = (-1)^floor(j/2) b_j / j! (j = 0, ..., 19), and evaluates P_1(11/7) and P_{-1}(33/7) by Horner's rule; asserts the displayed fractions n_+/d_+ and n_-/d_-, P_1(11/7) > 2, P_{-1}(33/7) - P_1(11/7) > 1, 30 * 5^20/20! < 1/500 and 31 * 3/1260 + 1/500 < 1/12 | exact rational | `det_rational.out` (ends `PASS`) | < 1 s |
| Appendix E (Sections E.1-E.3), proof of Theorem 20 | `stokes.py`: reads the polynomial witnesses as integer numerators over 2^384 and checks with integers every inequality stated in Sections E.1-E.3 (constants, orbit and derivative bounds, the finite Jacobian and its inverse, the interpolation bounds, the root bounds, the two response vectors, the inverse-orbit tests and the horn-coefficient enclosure) | exact integer | `stokes.out` (ends `PASS all integer inequalities`) | 36 s |
| Appendix E (Section E.4, matching jets), Proposition E.7 | `match.py`: the dyadic defects of the four matching slots with spatial cutoff 132, the map tails, orbit arguments and derivative products, and the trial coefficients of the table in Section E.4 | exact integer | `match.out` (ends `PASS matching`) | 26 s |
| Appendix E (Section E.4, horn coefficient), Proposition E.7 | `horn.py`: the sixteen inverse chains and the control at height -2.5, their defects, positions, derivative floors and prefix products, the repelling velocity and the two Fourier averages | exact integer | `horn.out` (ends `PASS orbit defects and first Fourier sums`) | 18 s |
| Appendix E (Section E.4, spectral jet), Proposition E.7 | `spectrum.py`: the whole residual polynomials of the eigenvalue problem in the four slots, by Laurent coefficients up to input degree 550 and the monomial tail at radius 1/2 | exact integer | `spectrum.out` (ends `PASS both spectral jets`) | 13 s |
| Appendix E (Section E.4, signs), Proposition E.7 | `controls.py`: the rational intervals for L_1, gamma_2, I_q, N_q, I_delta, N_delta and the reciprocal margin, and finite controls of the run identity (7.18) | exact rational | `controls.out` (ends `PASS ...`) | < 1 s |
| Appendix E (Section E.4), regeneration only | `make_jets.py --check`: regenerates the trial jets from `center.json` and compares with `jets.json` | floating point (witness only) | (prints `PASS regenerated trial agrees with jets.json`) | 150 s |
| Appendix E (Section E.5), Lemma E.9 | `strip_input.py`: the limiting return polynomial, the trial vector, the 22 words, the induced residual and the disk bounds | exact integer | `strip_input.out` (ends `PASS induced spectral polynomial`) | 4 s |
| Appendix E (Section E.5), Lemma E.10 | `strip_mode.py`: the two radii, the enlargement to radius .40, the clock defect, the spatial residual and the signed odd moments | exact integer | `strip_mode.out` (ends `PASS repelling polynomials`) | 7 s |
| Section 7.8, (7.24); Lemma E.10 | `strip_controls.py`: the margin of (7.24), the gamma-moment margin, the mixed inversion formula (7.26) and its degenerate controls | exact rational and 60-digit decimal (diagnostic lines) | `strip_controls.out` (ends `PASS ...`) | < 1 s |
| Appendix C (Lemmas C.1, C.3; Proposition 6.2) | `period_bounds.py` | exact rational | `period_bounds.out` (each group `PASS`) | < 1 s |
| Computer-assisted Proposition 3.10, proof of Theorem 4 | `cel_rows.py`: for each even m <= 254 isolates l_m by two strict residual signs at radius 2^-1350, computes the kernel coefficients and the moments of the two invariant measures by the recurrences of Section 3.5, and asserts I > 0, M < 0, Q > 0 on the enclosing ball, at 1600 bits | Arb balls | `cel_rows.out` (ends `PASS`) | 5 s |
| Theorem 17 (proof), Appendix C (defects) | `smallperiods/bounds.py m 1024 1 128` for m = 0, 1, 2 and `bounds.py m 2048 1.08 64` for m = 1, 2: input norms and defects of the shape and spectral systems at the roots of unity, with spatial tails | Arb balls | `unit0.out`, `unit1.out`, `unit2.out`, `outer1.out`, `outer2.out` | 3 min each (unit), 1 min each (outer) |
| Theorem 17 (proof), Appendix C (transfer, multipliers) | `smallperiods/transfer.py`, `smallperiods/extra.py`: angular-derivative transfer of the input bounds to the circle of radius 1.08, coefficient totals and scalar margins; second-radius tails and multiplier bounds on the 640 nodes | Arb balls | `transfer.out`, `extra.out` | < 1 min |
| Theorem 17 (proof), Appendix C (inverse on the disk) | `smallperiods/inverse.py 48 36 m 640 96` for m = 0, 1, 2: finite derivative, dyadic candidate inverses, products, outgoing blocks and the interval discrete Fourier transform of the candidates | Arb balls | `inverse0.out`, `inverse1.out`, `inverse2.out` | 5 min each |
| Theorem 17 (proof), Appendix C (folds; period two) | `smallperiods/fold.py`: the brackets, signed slopes, critical values, coefficient test and X-derivative; `smallperiods/real0.py`: the shared shape rows, the squared-modulus comparisons and the real derivative test at period two | Arb balls | `fold.out` (ends `PASS 2`), `real0.out` (ends `PASS period two`) | < 1 min |
| Proposition C.7 (proof) | `smallperiods/tipinverse.py 164 410`, `tipcheck.py 680 1510`, `gluetip.py`, `specinverse.py 164 430`, `speccheck.py 1140`: inverse at the base point, predictor defect and critical-point test, gluing, spectral inverse and spectral residual of the split system | Arb balls | `tipinverse.out`, `tipcheck.out`, `gluetip.out`, `specinverse.out`, `speccheck.out` | 1-3 min each |
| Theorem 17 and Proposition C.7 (scalar steps) | `smallperiods/scalar_bounds.py`: the scalar inequalities of both proofs (Lemma C.6 margins, Neumann and contraction constants, tail sums) | Arb balls | `scalar_bounds.out` (ends `PASS scalar arithmetic`) | < 1 s |
| Remark 5.7 (after Theorem 9), equation (5.10) | `first_order_values.py`: continues the doubling fixed point from d = 2 to the thirteen orders d = 400/j, j = 4, ..., 16, by Chebyshev collocation and Newton's method in the signed-root form, and extrapolates polynomially in 1/d; the paper states q = 0.03338106, q_1 = 0.521961, delta_inf = 29.57630, delta_1 = -470.39 | 512-bit floating point (python-flint midpoints) | `first_order_values.out` | 75 s |

## Notes

- The equation, lemma and theorem numbers above are those of the paper's
  current version.
- In `first_order_values.py` the check at d = 2 against Feigenbaum's
  constants (alpha = -2.502907875095892822283902873218...,
  delta = 4.669201609102990671853203820466...) is asserted to 25 digits.

## The program for period two

The folder `periodtwo` contains the program of Computer-assisted
Proposition C.10 (the finite inequalities in the proof of Theorem 17(2):
the exact Taylor radii |s_f|/16 of the two readouts on the slice of period
two and their nearest singularities).

- `periodtwo/code/` holds the scripts. They use python-flint (Arb balls) and
  NumPy, and were run with Python 3.13.2, python-flint 0.9.0 and NumPy 2.2.4.
- `periodtwo/output/` holds the final outputs: the aggregated torus bounds
  (`agg_base.json`, `agg_envz.json`, `agg_envx.json`, `agg_resz.json`,
  `agg_resx.json`, with logs), the assembled record `cert.json`, the
  coverage record `coverage.json`, the negative controls (`*_neg*`) and the
  list of exit codes `exits.txt`.

- `periodtwo/data/` holds the shipped inputs: `moving-frame.txt` (the
  frame c, C, log R, log r), `trial-512-68.txt` (the scale polynomial A;
  both are exact decimal data read by the checks) and `predictor-768-80.npy`
  (a floating-point predictor used only to seed the first node solves).

The data. The checks read the data of the paper's Appendix C: the frame and
the scale polynomial above, the real polynomial predictors of the shape and
spectral tuples (dyadic coefficients, about 1.3 GB in NumPy format), the
polynomial matrices C of the right-inverse proposals (about 1.9 GB), the
node values of these data on the parameter grids (computed from them in ball
arithmetic by `nodevals.py` and `inv_cval.py`), and the local data of
Proposition C.7 (`base-tip.txt`, `tip-series.txt`, `base-spec.txt`,
`spec-series.txt`, the same files as in `smallperiods`). The predictor and
proposal arrays are too large to ship. `periodtwo/code/regenerate.sh`
regenerates all of them, and the node values, from the shipped inputs; it
lists the exact commands, in the order in which they were run. The
proposal steps (`solve.py`, `fit.py`, `inv_prop.py`, `inv_fit.py`) use
floating-point linear algebra before rounding to dyadic midpoints, so
bit-identical output is expected with the same library versions but is not
guaranteed with another BLAS. Nothing depends on this: the checks trust no
proposal, and on any regenerated data they test every inequality afresh.
The arrays checked for the paper have these SHA-256 hashes:

| file | content | bytes | SHA-256 |
|---|---|---|---|
| `pred_shape.npy` | shape predictors (3203 series, z-degree < 6144) | 629735552 | `16aa5017e8a77fd10308fc93d86f1e7fde2a7f80422222e27cd6ce7a9e12d07a` |
| `pred_spec.npy` | spectral predictors (3203 series, z-degree < 6144) | 629735552 | `5d465b1e2b85603faecca45bdba3afb8fa69d6a686b5b813e0b994944548c888` |
| `cfit.npy` | matrices C of both derivatives (z-degree < 3072) | 1918156928 | `58d0cbeb210d26ae336fef3f9b147c44036a98970dd6a5b9ac355d90ac51ae62` |
| `cvals/cvals_all.npy` | ball values of C at the nodes (2049 by conjugation) | 3838186928 | `8cd1e2b450132f24c43002532e9ed421194adb5816b07acae7dcbb1d13d4c71a` |
| `seed4096_shape.npy` | 4096-grid shape fit (seeds of the second solve) | 419823744 | `34fcb79f19dc2b9c40d4021914c7fed9106b9dc1ce65ab46f1cb89050b0e0621` |
| `seed4096_spec.npy` | 4096-grid spectral fit (seeds of the second solve) | 419823744 | `c9e2a966d9496619426efb142b9a3a2fdfa1ac750a60d31da87ad1c3d27ded8e` |
| `moving-frame.txt` | frame (shipped) | 14856 | `8de805ecd7b0efc66c35f9a8fe277bb98797e60fdde1d72e4f36dae17520cffd` |
| `trial-512-68.txt` | scale polynomial A (shipped) | 22875 | `c81287587b08e823862b4a6c24e44310c71dde3a65d7a6c98556dff240751d1c` |
| `predictor-768-80.npy` | float seed predictor (shipped) | 8931488 | `5ff27b17941f348916299a4b1e5040803e7c801577abbe30322bc741a7bead81` |
| `base-tip.txt` | local data of Proposition C.7 (shipped) | 398170 | `ab10cc1ca88e0b8b4603a358960e23c3ec710cca794d62b7be21db9c3f0dfe1f` |
| `tip-series.txt` | local data of Proposition C.7 (shipped) | 3134832 | `215f263b6c3976ca44be13723434618110c0c7c048b28ee04fa9e8372322b793` |
| `base-spec.txt` | local data of Proposition C.7 (shipped) | 245350 | `29131ecaa87a914f7a666f50650795e6c319f78a16975785db59b877b7555d1a` |
| `spec-series.txt` | local data of Proposition C.7 (shipped) | 1229715 | `cb4eaec9209c867cbf4cd37c8f56dbbf3ffd93155a7f2afdaa0b118147308783` |

Node values (`nv/<grid>_<shape|spec>_limbs.npy` and `_rad.npy`; grids g16 = 16384 nodes at |z| = 1.001, g4z = 4096 at 1.02102, g8z = 8192 at 1.013012, g32 = nodes 0-1025 of 32768 at 1.001, g4w = 4096 at 1.01101, g8w = 8192 at 1.01101):

| file | SHA-256 |
|---|---|
| `nv/g16_shape_limbs.npy` | `39ebe6f420062197616a02f11102fd0c8543eedc785d4494bd9f83ba546e594c` |
| `nv/g16_shape_rad.npy` | `9c7ba25d3575548e7ca2bccccd2de85e119e3760ef5344d1fc6024d5b5f0d689` |
| `nv/g16_spec_limbs.npy` | `680fa5131f976edb9767d838843459e659740f9239ffb57ea31de9727293bc4d` |
| `nv/g16_spec_rad.npy` | `abd4c27ae70bf615433b666959e088c3f47b8b4b427ec6dbbf53fdcb59e6981f` |
| `nv/g32_shape_limbs.npy` | `af263975296ad9873af59cfdb3f2f51077a4f22e27d690727ffbdf2b12e78932` |
| `nv/g32_shape_rad.npy` | `72eef3da5c25158a250f2a108cd2cff9e5362a9c7f4d905282996acc2a1beb59` |
| `nv/g32_spec_limbs.npy` | `16c3b2862984d7bc5be7616960d7ec56487f59dc88b3a0686ad60f6963dd4111` |
| `nv/g32_spec_rad.npy` | `5913ec7f7fb3ad29bb4d9ac15e55f9c51b63fb16c3aea55e4089b9db2a3e84f4` |
| `nv/g4w_shape_limbs.npy` | `de2e062d8f932e05eb1f1012a99dbb7532587a6f462f10afbc480b425a023cfe` |
| `nv/g4w_shape_rad.npy` | `58807f49e86eb9cb39dc8784cead7d6995be8f36b30b494dd29e1af5bff7b8f2` |
| `nv/g4w_spec_limbs.npy` | `e01de9e117d90ec21b33d8b4b6243205bff397c19e63ca31a6eb7c28ec3e0857` |
| `nv/g4w_spec_rad.npy` | `304ce3d96b10f74dc134b3362374fea4ccf2549a7f8b3cc970057f426fb5a684` |
| `nv/g4z_shape_limbs.npy` | `faf60ae97db4d1b7a6e8df7907bd2ed37e6fab1883739f0346e2e3aaa63733f0` |
| `nv/g4z_shape_rad.npy` | `2ab92ea8e31083dbf8f337bbd9b8216ef4b6ab5f287e50124ff2dc23bb4cd7d2` |
| `nv/g4z_spec_limbs.npy` | `8d5c0b4f10a273ac7a571033e58886cf5d9ed7ba51b5b1e5c82a1effabac4708` |
| `nv/g4z_spec_rad.npy` | `34e9f86c26d68ec0da8f3624c1a6b6c2d4d562109d78778e82d7f42a53a9e8e7` |
| `nv/g8w_shape_limbs.npy` | `1a239ba868b508cb28e1002dfbf807d438dea556ba143576ea066dd2411e0b81` |
| `nv/g8w_shape_rad.npy` | `fb65ad60cdceaeaf33d354eec78cde4504a176b4911dded3a6aa5773c8e45fec` |
| `nv/g8w_spec_limbs.npy` | `949d7d45e22c67319801c985150b426ad71c8f4fc92247bf1f6fa33b2288f845` |
| `nv/g8w_spec_rad.npy` | `ed1fb2425fcd1847ed51b4c9eb6e1d3fff88d4d5d44ddf9072a0de5393e92f50` |
| `nv/g8z_shape_limbs.npy` | `342111091301cfc52b8c2dcf5ce05ef653839e85fca7cd0e3c7540ed3b030a74` |
| `nv/g8z_shape_rad.npy` | `25410fc5bb8f56e721e7daf9cd0d613982b7a9dabcd5c19e005ddae3984e03ac` |
| `nv/g8z_spec_limbs.npy` | `d1a414377a2540effdeb54925c7b9c32179f54209842b5d13de8e286e90025c3` |
| `nv/g8z_spec_rad.npy` | `3bca54f4f5558c1831e0d850ae317fe30105d846fb3e118bdfebc9ac49756546` |

Correspondence with the paper. The comments in the code refer to the items
of Computer-assisted Proposition C.10 by the labels K1-K12:

| label | item of Proposition C.10 | script |
|---|---|---|
| K1 | data: frame, scale polynomial, predictors, the projections P and P' of Table 2, the matrices C | `pred.py`, `basis.py` |
| K2, K3, K6, K10 | items (1) envelopes, (2) zero-freeness and windings, (5) high inputs, on covers of the torus T_1 by closed cells | `torus.py` (base mode), `agg_torus.py`, `tor.py` |
| K4 | item (3) the contour | `contour.py` |
| K5 | item (4) matching at z_c | `match.py` |
| K7 | item (6) finite inputs: node values of the defect, the outgoing part and the reconstruction at the 4096 parameter nodes, with the spatial interpolation error on T'_{1.04} (640 nodes), and the parameter transfer from T_{1.01} | `inv_check.py`, `inv_uc.py`, `inv_cval.py`, `torus.py` (env modes), `cert_agg.py` |
| K8 | item (7) residuals: node values, and the transfer from T_{1.01} and T'_{1.12} | `res_check.py`, `nodevals.py`, `torus.py` (res modes), `cert_agg.py` |
| C5 | item (8) analyticity on the enlarged polydisks | `torus.py` (env and res modes), `agg_torus.py` |
| -- | arithmetic of Lemma C.9 and the nonlinear step (eta < .53, inverse bound below 10^10) | `cert_agg.py` |
| -- | completeness of every cover and node set | `coverage.py` |

The comments also refer to sections of the analytic criterion by the labels
A1 (the chart, the marking and identification, the contour, the linear
reduction, the Hardy-space complement, the nonlinear step and the transfers:
the paragraphs of Appendix C from "The chart" to "The nonlinear problem")
and A3 (the right inverse from the columns of P', Lemma C.9).

Proposal scripts (untrusted, used only to produce data): `fl.py` and
`solve.py` (the shape and spectral systems in floating point and their node
solutions), `fit.py` (polynomial predictors from the node solutions),
`fT.py`, `inv_prop.py` and `inv_fit.py` (right-inverse proposals and their
polynomial fits). `mp.py` implements the two systems in Arb and is used both
to refine proposals (midpoints only) and by the checks (rigorous
enclosures). `mj.py` holds jet majorants that the final checks do not use.

Running. `finalize.sh` runs the aggregation, the assembly `cert_agg.py`,
the negative controls and `coverage.py` on the outputs of the cell and node
checks. `regenerate.sh` rebuilds the data first (see above). The cell and node checks (`torus.py`, `contour.py`, `match.py`,
`inv_check.py`, `inv_uc.py`, `res_check.py`) are run first, each on its
range of cells or nodes; their usage lines give the arguments. Paths to the
data folder are set at the top of `finalize.sh` and must be adapted. A check
exits with code 1 if any of its inequalities fails; each negative control
perturbs one quantity and must exit with code 1. The whole verification used
about 166 CPU hours.
