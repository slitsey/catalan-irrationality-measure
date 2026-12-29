# Ancillary files

Scripts and saved outputs for the computer-assisted parts of the paper
"The poles of the resolvent of the Feigenbaum linearization". They are
available in the folder `paper-resolvent/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

The Node scripts use only the standard library and were run with Node.js
v24.22.1. The Python scripts use the standard library (`fractions`, `math`,
`json`, `re`, `cmath`); `sweeps.py` also uses NumPy, only for integer matrix
products with object arrays. They were run with Python 3.13 in isolated mode
(`python -I`). The program assertions use integers or exact fractions. The paper also evaluates
closed scalar inequalities from its displayed formulas. Floating-point numbers only propose trial
coefficients or print diagnostics.

## Run order

Run from this folder.

    node low5.js                  # compare with low5.out; writes w4.json
    node cones5.js                # compare with cones5.out; writes tmp120.json
    python -I reductions.py       # compare with reductions.out
    python -I comparisons.py      # compare with comparisons.out
    python -I circle_return.py    # compare with circle_return.out
    python -I sweeps.py           # compare with sweeps.out

Output is deterministic, and the saved `.out` files are the outputs of these
commands. The Python scripts read `low5.js` (the coefficients of the profile
polynomial), `tmp120.json` (the saved inverse proposal) and `w4.json` (the
saved local solution), so run the two Node scripts first. Each script stops
with an exception if any inequality fails. Running times are a few seconds
each.

## Contents

| file | what it checks | paper section |
|---|---|---|
| `low5.js`, `low5.out` | enclosure of the fixed point (radius 1e-15, displacement 2.62e-24, contraction 4e-7), local inverse of the branch, local solution and shifted inverses | Section 9 (also Section 6 for the displacement and contraction) |
| `cones5.js`, `cones5.out` | Newton proposals for the Taylor coefficients of the inverse h, the slope and the root, their residuals and norms in the 120-coefficient quotient; writes `tmp120.json` | Section 6.4 |
| `sweeps.py`, `sweeps.out` | the polynomial branches in the coordinate (psi - t)/1.4, the polynomial column-tail bounds used to estimate T - T_0, and for m = 2,...,15 the two triangular sweeps, the right and left vectors and all the tests of (6.4) and (6.5) | Section 6 |
| `reductions.py`, `reductions.out` | the scalar inequalities on the profile polynomial for Proposition 2.1, and on the saved inverse for (G1) on the slit, the first image in (G2) and in (G3), with the radius-two derivative errors | Sections 2 and 7.9 |
| `comparisons.py`, `comparisons.out` | the coefficient inequalities for h_2,...,h_9 used in the second return of (G2), the Bernstein test of degree 176 for (G1) on the circle, and the paired forcing comparison for (G4) | Section 7.9 |
| `circle_return.py`, `circle_return.out` | the returns from the circle for (G3), the mean-square bound for (G5), and the four circle moments of Lemma 7.8 | Sections 7.9 and 7.10 |
| `certify.js` | the original arithmetic library of the computation. No script reads it and the paper does not use it | not used |
| `geo4.js`, `geo4.out` | the earlier mesh certificate of the contour geometry and circle moments. Kept as an independent cross-check; the paper no longer uses it (Section 7.9 proves (G1)-(G5) and Lemma 7.8 replaces the moments) | not used |
| `prop_numbers.py`, `prop_numbers.out` | the earlier subdivision and bisection evaluation of the constants of Proposition 2.1. Kept as an independent cross-check; the proof now uses `reductions.py` | not used |

## `cones5.js`: what the paper cites and where it is printed

`cones5.js` is a standalone script: it copies the arithmetic it needs (BigInt
polynomial balls at scale 10^94, 120 retained coefficients), has no
regular-expression patching, no `.replace` and no `eval`, and does not read
`certify.js`. Its output is byte for byte the saved `cones5.out`, and the file
`tmp120.json` that it writes is byte for byte the saved one. (`toFixed` splits
a decimal string on its exponent; that is input parsing only.)

Line 1 reports the unweighted coefficient sums for the saved inverse, slope,
square-root and reciprocal proposals and the two computed residuals in the
120-coefficient arithmetic. The printed residuals describe this rounded
calculation. The independent enclosure evaluates the residuals of the exact
saved decimals in the same quotient. Silent checks are `limit(...)` calls in
the code that stop the script with an exception if they fail.

| paper (Section 6, su:ca1) | inequality cited | output or check |
|---|---|---|
| the data | In the quotient modulo y^120 the inverse-proposal residual is below 1e−35 at radius 7/4 and below 1e−50 at radius 1. | Silent `weighted` and `inverse residual` checks in rounded arithmetic. The exact saved-decimal residuals in the quotient are independently enclosed. |
| same | At radius 7/4 the inverse proposal has norm below 2.5 and its difference from 1 has norm below 2. The inverse-validation multiplier is \(1+.7P_f'(H)\), with norm below .6 at radius 7/4 and .3 at radius 1. | Silent `weighted` and `slope` checks use the saved slope and fixed-point arithmetic. Independent bounds apply the multiplier directly to the exact saved inverse proposal. |
| same | In the unit quotient the computed reciprocal of the square-root proposal is checked against 27 and the independently enclosed exact quotient reciprocal has norm below 16. The square residual is below 1e−50. | Line 1 and silent `root` check, with the independent exact-decimal enclosure. |
| same | The saved slope has unit norm below 1.63. The validation uses absolute-coefficient curvature bounds 3 and 10 on the padded norm balls. | Silent `slope` check and the independent majorants for \(P_f''\). |
| same | The signed scale center \(P_f(1)\) differs from \(q=f(1)\) by at most 2e−15. | Silent `scale` checks the center against −.39953528 with tolerance 1e−8. Proposition 9.1 supplies the smaller error about the center. |

In the paper the inverse proposal is written \(\hat h\) (here H). The unit
norm of the saved proposal, below 1.517, is also asserted by `reductions.py`.

Lines 2 to 4 of `cones5.out` (`upper`, `lower`, `PASS fixed inverse`) report a
ten-row inverse and two majorants for the modes 6 to 15. The paper no longer
uses them: Section 6 treats the modes 2 to 15 by `sweeps.py`. They are kept as
a cross-check, since the script must run to write `tmp120.json`.

## `low5.js`: what the paper cites and where it is printed

`low5.js` is a standalone script. It copies the arithmetic it needs (BigInt
polynomial balls at scale 10^94, with a floating-point matrix inverse used only
to propose an approximate inverse, which is then checked with integers). It
has no regular-expression patching and no `eval`, and it does not read
`certify.js`. Its output is byte for byte the saved `low5.out`, and the file
`w4.json` that it writes is byte for byte the saved one.

The lines of `low5.out` are numbered below from 1. Comparisons marked
"silent" are `limit(...)` checks in the code that stop the script with an
exception if they fail.

| paper (Section 9) | inequality cited | `low5.out` line, or the check in `low5.js` |
|---|---|---|
| fixed-point enclosure, Prop. 9.1, part (1) | normalized norms of the two inner arguments less than .497 and .699 | line 1, `xA` = .49679, `xS` = .69862 (the comparisons with .497 and .699 are silent, in `fixedPoint`) |
| same, part (1) | on the ball of radius .0009, \|F(1)\| > .398, the outer numerator has norm below 1.994, and \|D^2 R\| < 1.3e8; the slope tail, the derivative losses and the outer numerator use the absolute majorant M(P,r) = sum \|P_i\| r^i (function `majorant`) | silent, in `fixedPoint` (`composition domains on the analytic ball`, `Newton bounds`); the Cauchy factor 1.3e8 is the constant in `lip`, printed as `lip` = 2.678e-7 on line 1 |
| same, part (2) | approximate inverse extended by -I; derivative of the Newton update below 4e-7, as the sum 1.476e-8 + 2.855e-9 + 2.7e-7, where the omitted-column bound is \|L\|\|alpha\|(\|x_S^32\| + \|factor x_A^32\|) | line 1: `low` = 1.4755e-8, `high` = 2.8544e-9, `lip` = 2.678e-7; the comparisons with 1.476e-8, 2.855e-9 (`column bounds`) and 4e-7 are silent |
| same, part (2); Section 6.2 | displacement below 2.62e-24 on the ball of radius 1e-15 | line 1: `defect` = 2.618e-24, `radius` = 1e-15; the comparison is silent |
| same, parts (4) and (5) | F' < -1 on [0,1.001], from P_1 < -1.527 and the slope tail sum_{i>=2} i\|P_i\| 1.001^(i-1) below .305; the real interval for q = F(1) is (-.4, -.399), and G(q) > .7 | silent, in `fixedPoint` (`decreasing real branch and normalization`, `real scaling interval`, `disjoint restrictive intervals`) |
| Section 9, local inverse | displacement below 8e-16 | line 2: `defect` = 7.885e-16 |
| same | derivative norm below .601 | line 2: `contraction` = .60069 |
| same | norm of (U - .56)/.33 below .882 | line 2: `ux` = .88175 |
| same | enclosure radius 1e-13 | line 2: `radius` |
| local solution W | inverse of I + K on the first 60 rows has norm below 4; printed 3.07 | line 3: `inner_inverse_norm` = 3.0672 (the defect allowance .0016 and the bound 4 are silent) |
| same | solution error below 1.7e-11 | silent, in `verifyW` (`W solution error`); the polynomial is written to `w4.json` |
| shifted inverses L_h, h0 = 5 | L_h at most 1.62 | line 4: 1.61799 |
| same, h0 = 10 | L_h at most 1.22 | line 5: 1.21546 |
| same, h0 = 16 | L_h at most 1.06 | line 7: 1.05018 |

Lines 6 and 8 to 11 of `low5.out` (the shift 15 and the bordered systems for
the eigenvalues 1 and Q^2 and for the negative eigenvalues m = 2 and m = 4)
are no longer used by the paper. The eigenvalue 1 is treated by the real
comparison of Section 9.4, and the modes 2 to 15 by `sweeps.py`. They are kept
as a cross-check.

## The Python scripts

`reductions.py` asserts, with exact fractions: the coefficient bounds of
Proposition 2.1 (P_0 = 1, -1.528 < P_1 < -1.527, the sums .305 and 2P_2, the
brackets for a, Q, psi and beta, and f(Q) > .75); the radius-two derivative
errors 1e-6, 1e-5, .01; g(2) > .615, g'(2) < 0, -h(2) < .632, h(-2) < 2.695;
h_0 + h_1 + h_2 > .012; the final inequalities for the first images; and the
unit norm of the saved inverse.

`comparisons.py` asserts the five coefficient inequalities for h_2, h_4, h_6,
h_8, h_9; the Bernstein test (minimum above .36012) and the tail bound for
(G1) on the circle; and the paired forcing comparisons for (G4) (the two
residual norms, Re p > .332, the even coefficients of Y, the tails at 65 and
17, and the sums of w_0 and w_0' at 1.001), ending with the line
`G4 polynomial checks passed`. The later parts of the script (lines from
`fixed,der,sec` to `PASS real reductions and control`) check polynomial
comparisons for the local operator and a one-atom control example that the
paper does not use.

`circle_return.py` asserts the residuals, modulus bounds and Bernstein bounds
for P_0,...,P_4 and D_0,...,D_3, the trial values B, W_1,...,W_4 and the
integral 24.09 (line `PASS circle`), and the density identities, Bernstein
bounds and integrals of Lemma 7.8 (line `PASS moments`).

`sweeps.py` asserts the branch data (6.2), the column tails giving (6.3), and
for each m = 2,...,15 the tests (6.4) and (6.5) (one printed line per m),
ending with `PASS signed jet comparisons` and `PASS profile comparisons`.
