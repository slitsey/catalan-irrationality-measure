# Irrationality, transcendence and arithmetic dynamics

Thirty-one papers. Papers 8 to 31 are the current work, listed first and newest first. Papers 9 to 23 concern
polynomial dynamics and Padé approximation: reciprocal sums along integer quadratic orbits, the Feigenbaum fixed point
and its renormalization spectrum, postcritically finite parameters, Böttcher coordinates, Poincaré functions and Padé
approximants. Papers 24, 26, 28, 29 and 30 concern Mahler's method for nonlinear Mahler equations. Papers 25, 27 and
31 concern ramification and Galois groups in towers of function fields defined by Witt vectors. Paper 8 derives
irrationality exponents of Gamma values at rational points from OpenAI's December 2026 theorem on curve periods. None
of papers 8 to 31 has a Lean proof of its own.
The irrationality exponent `μ(ξ)` of a real number `ξ` is the infimum of the `μ` such that `|ξ − p/q| > q^(−μ)` for
all integers `p` and all sufficiently large integers `q`.

Papers 1 to 7 concern irrationality exponents of explicit constants, with a Lean 4 formalization of their measures.
These measures are superseded by OpenAI's theorem, and the papers are kept below as an
[archive](#archive-irrationality-exponents-papers-1-to-7).

## Papers 8 to 31

### 31. The upper ramification filtration of nonlinear Witt towers

S. Litsey, *The upper ramification filtration of nonlinear Witt towers* (2026), Hexagon preprint
[`hexagon:2612.11844`](https://hexagonmath.org/2612.11844): LaTeX source and PDF in
[`paper-witt-filtration/`](paper-witt-filtration/) (`witt-filtration-hexagon.tex` is the single-file version). This
paper has no Lean proof. Let `p` be an odd prime and `Φ` a polynomial with Teichmüller coefficients. The inertia group
at `y = 0` of the Witt tower `g = [X] + Φ(σg)` of paper 25 acts on the solutions through a closed subgroup of the
Nottingham group over `Z_p`. The paper determines its upper ramification filtration on jets of every weight `w`.
Through weight `p` the logarithms of the upper groups are sums of Frobenius columns of Witt residues, with no Lie
closure. This specializes Abrashkin's nilpotent Artin–Schreier theory to the tower. Above weight `p` the logarithm of
an upper group need not be closed under addition, already at the bottom of the filtration. Above the index `wD·p^c′`,
with an explicit defect `c′` between `⌈log_p w⌉` and an explicit constant, it is the column span of one canonical
residue series, and it is multiplied by `p` when the index is. At every weight the filtration, its orders at every
precision and all its jumps are determined by finitely many monodromy groups of constant Frobenius equations, computed
from the unit root of the tower. Below weight `p` every jump is given in data of `Φ`, by a recursion over cyclic pairs
and Witt vector conductors, with a closed form at depth zero and a Newton bound by the Schwarzian of `Φ`. The paper
applies these results to composites of branches and to normal closures.

### 30. Inverse histories and critical values of nonlinear Mahler equations

S. Litsey, *Inverse histories and critical values of nonlinear Mahler equations* (2026), Hexagon preprint
[`hexagon:2612.11816`](https://hexagonmath.org/2612.11816): LaTeX source and PDF in
[`paper-mahler-histories/`](paper-mahler-histories/) (`mahler-histories-hexagon.tex` is the single-file version). This
paper has no Lean proof. Let `P(z, T)` be a polynomial with algebraic coefficients, monic of degree `t ≥ 2` in `T`,
and let `d ≥ 2`. A solution of `H(z) = P(z, H(z^d))` is determined by a backward orbit of `p = P(0, T)`, its center
history. Its values at the points `α^(d^i)` form a marked history. The paper classifies the solutions algebraic over
`C(z)` for all `d` and `t`. Outside a global polynomial translation there are at most `t − 1` of them, all periodic
and polynomial, and the bound is attained for `p = T^t`. For `d > t^6`, a history with an algebraic center and an
algebraic marked value at one algebraic point `α` with `0 < |α| < 1` is on this list. For `p = T^t` the set of
endpoints `(x, H_0(0), H_0(x))` contains no other algebraic curves, and it meets every other algebraic curve in a set
of Hausdorff dimension zero. At the zero history the marked value becomes an entire function of `log u_0`, where `u_0`
is the center. Its critical values are explicit algebraic numbers that accumulate only at the normalized value `F(α)`.
For laws `T^t + R(z)` the local inverse monodromy at `F(α)` acts through iterated wreath products of cyclic groups and
selects the normalized history. The positions of the critical values determine two further numbers `K(α)` and `A(α)`.
For `F(z) = z + F(z^d)^t` and algebraic `α` in `(0, 1)`, at least two of `F(α), K(α), A(α)` are algebraically
independent when `4ρ² − ρ − 2 < 0`, with `ρ = log_d t`. This covers `(d, t) = (7, 4)`, which lies above the threshold
of paper 24. All three are algebraically independent when `d > t^√2`.

### 29. A golden-ratio threshold for arithmetic interpolation

S. Litsey, *A golden-ratio threshold for arithmetic interpolation* (2026), Hexagon preprint
[`hexagon:2612.11813`](https://hexagonmath.org/2612.11813): LaTeX source and PDF in
[`paper-golden-interpolation/`](paper-golden-interpolation/) (`golden-interpolation-hexagon.tex` is the single-file
version). This paper has no Lean proof. Let `d, t ≥ 2` and `ρ = log_d t`. An algebraic value of a solution of
`F(z) = P(z, F(z^d))`, with `P` in `Z[z, Y]` monic of degree `t` in `Y`, forces the polynomials that interpolate `F`
on the circles `z^(d^m) = α^(d^k)` into one tower of number fields with controlled degrees, heights and denominators.
The paper asks what such interpolation data force on an integer power series when no functional equation is assumed.
The answer changes at the golden ratio `φ = (1 + √5)/2`. If `ρ ≥ φ`, one tower carries a continuum of algebraically
independent series, all with the same dyadic value at `1/2`. If `ρ < φ`, the series carried by any tower, together
with their `d`-kernel series, have transcendence degree at most `⌊ρ/(1 − ργ)⌋` over `C(z)`, with `γ = ρ/(1 + ρ)`.
These series are countable, finitely many once the fields and the constants are fixed, and rational when `d > t^√2`.
Near the top of this range the data force a rational functional equation of Mahler type. As a corollary, for monic
laws over `Z` with `F(0) = 0` and `d > t^√2`, the value `F(α)` is transcendental at every algebraic `α` with
`0 < |α| < 1` unless `F` is rational. For these laws this gives the scalar theorem of paper 24 at the complex place
without its two conditions on the orbit of `α`.

### 28. Algebraic approximation above the degree threshold

S. Litsey, *Algebraic approximation of values of nonlinear Mahler functions above the degree threshold* (2026),
Hexagon preprint [`hexagon:2612.11801`](https://hexagonmath.org/2612.11801): LaTeX source and PDF in
[`paper-mahler-above/`](paper-mahler-above/) (`mahler-above-hexagon.tex` is the single-file version). This paper has
no Lean proof. Let `G(z) = z + G(z^d)^t` with `G(0) = 0` and `ρ = log_d t`. Paper 24 proves that the values of `G` at
algebraic points of the punctured unit disc are transcendental at every place when `2ρ² < 1`, that is `d > t^√2`. When
`2ρ² > 1`, for instance for `(d, t) = (2, 2)` and `(7, 4)`, no single value is known to be irrational. The paper shows
that good algebraic approximations to these values are rare, at every place, with constants independent of the place.
At the complex place, consider the integers `b ≥ 2` for which `G(1/b)` has an approximation `ξ` of degree at most `r`,
height at most `T log b` and distance at most `b^(−C·T^a)`, with `a = (1 + 2ρ)/(1 + ρ)`. The sum of `log b` over them
is at most `K·T^η`, where `C` and `K` depend only on `d`, `t` and `r`, and `η = η(d, t) < 1`. The same bound holds at
every `q`-adic place. Above the threshold, if `G(1/b)` is algebraic of degree at most `r`, its height is at least
`c_r (log b)^(1 + 1/η)`. These results follow from one theorem for polynomial Mahler systems `F(z) = P(z, F(z^d))` of
rank one and degree `t > 1`. The algebraic inputs at which a polynomial relation of bounded complexity nearly
vanishes, without vanishing on the fiber of the graph, have a weighted count bounded by a power of the complexity with
exponent below one. Further consequences are a transcendence measure uniform in the point and the place when
`2ρ² < 1`, and a genericity theorem. Outside an exponentially small proportion of the algebraic inputs of bounded
degree and height, the values satisfy no polynomial relation of bounded complexity beyond those forced by the fiber.

### 27. Galois groups of nonlinear Witt towers

S. Litsey, *Galois groups of nonlinear Witt towers* (2026), Hexagon preprint
[`hexagon:2612.11673`](https://hexagonmath.org/2612.11673): LaTeX source and PDF in
[`paper-witt-groups/`](paper-witt-groups/) (`witt-groups-hexagon.tex` is the single-file version). This paper has no
Lean proof. Let `p` be an odd prime. The Witt vector equation `g = [X] + Φ(σg)` of paper 25 defines a tower of
function fields over `F_q(y)` that is not Galois. The paper determines its Galois groups. The solutions form a space
isometric to `pZ_p`, and the Galois group acts on it by power series over `Z_p` whose normalized Schwarzian derivative
vanishes modulo `p^κ`, where `p^κ` is the content of `T² S(Φ̃)(T)`. The local group at `y = 0` is the full group `P_κ`
of such series in the Nottingham group exactly when an explicit finite set of Artin–Schreier classes is linearly
independent. It is then the group of fractional linear series whose entries have derivatives in
`p^(κ + v_p(6)) Z_p[[z]]`. The global geometric group obeys an analogous criterion on the Kummer curve
`λ^(p−1) Φ̄′(y^p) = 1`. Both criteria can fail. For `p = 5` and `Φ = [4]T^49 + T^110 + T^174` the local group has
index 25 in `P_1`. Adding the term `T^115` gives the full group, with the same `κ`, the same Newton data of the
Schwarzian and the same derivative `Φ̄′`. So no finite list of these invariants determines the group. The paper
computes the orders of the Galois groups of the normal closures of all branches through weighted `p`-orderings. When
the global criterion holds, the global geometric group at length `N` has order `p^((p−1)N²/(2p) + O(N log N))`. Its
wild part is a Sylow subgroup of the symmetric group only for `N ≤ 2`, and for `N = 3` when `p = 3`.

### 26. Functions satisfying nonlinear Mahler equations

S. Litsey, *On the algebraic independence of functions satisfying nonlinear Mahler equations* (2026), Hexagon preprint
[`hexagon:2612.11662`](https://hexagonmath.org/2612.11662): LaTeX source and PDF in
[`paper-mahler-functional/`](paper-mahler-functional/) (`mahler-functional-hexagon.tex` is the single-file version).
This paper has no Lean proof. Let `τ` be the substitution `z ↦ z^d` or its inverse, acting on Puiseux series. The
paper gives a criterion for the algebraic independence of solutions of towers of nonlinear Mahler equations
`τf = ψ(f)`, with `ψ` rational over a difference field. The coefficients of `ψ` may themselves be transcendental
Mahler functions. A base is a field with no proper finite `τ`-stable extension. Over a base a solution is algebraic
only if it lies in the base. If it does not, adjoining it gives a base again, outside explicit ramification structures
with nine signatures in degree at least 2 and a two-point invariant set in degree 1. A tower is independent if and
only if no step lies in the closure of the earlier ones. Derivatives are independent unless the fiber carries an
invariant affine connection or a first-order equation has a solution. For `G_(d,t)(z) = z + G_(d,t)(z^d)^t` the paper
determines all algebraic relations among all derivatives at all arguments `ξz^q`, with `ξ` a root of unity and `q > 0`
rational, for any finite set of pairs `(d, t)`. In particular `z, G, δG, δ²G, …` are algebraically independent over
`C`, where `δ = z d/dz`. Two values `G_(d,t)(x)` and `G_(d′,t′)(y)` are algebraically dependent over
`C(z^(1/n): n ≥ 1)` exactly when `(d, t) = (d′, t′)` and `x^(d^u) = ω y^(d^v)` for some `u, v ≥ 0` and `ω^(dt−1) = 1`.
The paper also proves independence for further towers. They include the derivatives of `U = Σ z^(d^k)` together with
the parameter derivatives of nonlinear fibers over `U`, a coupled quadratic system, and two towers over `z^k + z^d`,
where no base exists. These results supply the independence of the functions that the value theorems of paper 24
assume.

### 25. Ramification and curves of nonlinear Witt towers

S. Litsey, *Ramification, normal closures and the curves of nonlinear Witt towers* (2026), Hexagon preprint
[`hexagon:2612.10974`](https://hexagonmath.org/2612.10974): LaTeX source and PDF in
[`paper-witt-towers/`](paper-witt-towers/) (`witt-towers-hexagon.tex` is the single-file version). This paper has no
Lean proof. Let `p` be an odd prime and `Φ(T) = Σ_{j∈S} [a_j] T^j` a polynomial with Teichmüller coefficients over
`W(F_q)`. Over `F_q(y)` the Witt vector equation `g = [X] + Φ(σg)`, with `X = y − Φ̄(y^p)`, defines a tower of
function fields `k_N`, separable of degree `p^(N−1)` and not Galois. The paper determines its ramification at every
place and shows that each of its hypotheses at infinity and at `y = 0` is necessary. At infinity the breaks are those
of a cyclic Artin–Schreier–Witt extension. At `y = 0` every branch follows a cyclic filtration after a tame step.
Under explicit conditions on `Φ` a branch of departure `ℓ` is Galois over the `y`-line exactly through length
`3ℓ + κ`, where `p^κ` is the exact power of `p` dividing an explicit Schwarzian. The paper determines the normal
closure at the first nonnormal length. At the critical places the local towers are governed by a unit-root character,
and a universal formula indexed by trees gives generators of every upper ramification group. The paper gives the genus
and the `p`-rank of the curve `C_N` with function field `k_N` for every `Φ`, with bounds for its `a`-number. The break
at infinity then shows that `C_N` has gonality `p^(N−1)` and that `C_N` determines the whole flag
`C_N → C_(N−1) → … → C_1 = P^1` below it. For monomials `[a]T^t` with `(p − 1) ∤ (t − 1)` the automorphism group of
`C_N` is cyclic of order `pt − 1`. Finally, for `q = p` and `p ∤ t`, the tower and bounds on the poles of the digits
determine the integral solution of `G(X) = X + G(X^p)^t` among integral series with the same linear coefficient and
coefficients at most `exp(C_* √m)`, for an explicit `C_* > 0`. The Galois groups of the tower are determined in paper
27, and its upper ramification filtration at `y = 0` in paper 31.

### 24. Values of nonlinear Mahler towers at every place

S. Litsey, *Algebraic independence of values of nonlinear Mahler towers at every place* (2026), Hexagon preprint
[`hexagon:2612.07039`](https://hexagonmath.org/2612.07039): LaTeX source and PDF in
[`paper-mahler-towers/`](paper-mahler-towers/) (`mahler-towers-hexagon.tex` is the single-file version). This paper
has no Lean proof. Let `d, t ≥ 2` and `G(z) = z + G(z^d)^t` with `G(0) = 0`. If `d > t^√2`, the numbers
`G(α), G′(α), G″(α), …` are algebraically independent for every algebraic `α` with `0 < |α|_w < 1`, at the complex
place and at every finite place `w`. For instance this holds for `(d, t) = (8, 4)` at `α = 1/2`, and for the 2-adic
numbers `G(2), G′(2), G″(2), …`. It follows from a full independence theorem for triangular polynomial systems over
`z^d`, proved by an interpolation determinant and a zero estimate in boxes of unequal widths, in which each new
derivative costs nothing. The analytic saving of the determinant can be earned at several places in one product
formula. This gives a joint inequality: a polynomial cannot be very small at the values of the system on a set of
places of large total weight, with constants that depend only on the system. A measure of algebraic independence
summed over places follows. Its dependence on the degree of the field cannot be removed, already for one function at
one real place. Let `p` be a rational map over a number field with a superattracting fixed point at 0, of local degree
`k` and degree `d`, and let `f_1, …, f_n` be power series, algebraically independent over `C(z)`, linked by an
algebraic correspondence between `f(z)` and `f(p(z))`. At every place the paper proves an inequality between the root
degree of the correspondence, a size factor, `k`, `d`, the exponent `a` of a Siegel lemma and an integer `r`. It
implies that the values `f_1(α), …, f_n(α)` at an algebraic point `α` of the basin with nondegenerate orbit have
transcendence degree at least `r`. For one function with `G(z) = φ(z, G(z^d))`, `φ` a polynomial of degree `t` in the
second variable, it gives the transcendence of `G(α)` for `d > t^√2`. For `G(z) = z + G(z^d)^t` the conditions of
Nishioka and Becker read `d > t²`. For triangular towers over `z^d` whose fibers have degrees multiplying to `t`, at
least `r` of the `n` values are algebraically independent when `(n+1)ρ² − (n−r)ρ − (n+1−r) < 0` with `ρ = log_d t`,
and all `n` are when `d > t^√(n+1)`. The proof uses an interface theorem proved by a Jensen formula on analytic
cycles, a zero estimate with exponent `n + 1` deduced from algebraic independence alone, and a Siegel exponent
`a = (1 + (n+1)ρ)/(1 + ρ)` computed from conformal and arithmetic radii. Over `z^d` the constant of the zero estimate
is made explicit. For `G` the constant `dt` is the least one valid for every degree, and it is attained in degree 1.
For linear systems the published theorems of Zorin and others are stronger, and the paper does not solve Mahler's
third problem. The algebraic independence of the functions, which every value theorem assumes, is proved in paper 26.
The values of `G` above the threshold `d > t^√2` are studied in paper 28.

### 23. Hankel pivots and Padé heights

S. Litsey, *Hankel pivots, Padé heights and the reduced denominators of Lambert sums, with an application to the
Feigenbaum resolvent* (2026), Hexagon preprint [`hexagon:2612.05580`](https://hexagonmath.org/2612.05580): LaTeX source
and PDF in [`paper-pade-heights/`](paper-pade-heights/) (`pade-heights-hexagon.tex` is the single-file version). This
paper has no Lean proof. For a power series whose coefficients are moments of geometrically contracting nodes and
weights, the paper measures the information in its Padé approximants in two ways: by the precision at which an
approximant detects the poles, and by the height of the exact data that describe it. Both are read off from the
shifted Hankel determinants, which it determines uniformly in the shift. On structured nodes the product of the field
degree and the height of any polynomial that detects the poles is at least a constant times `r(n + r)`, and with
rational coefficients the bound is attained on suitable moment data. On the `q`-harmonic grid the value at 1 of the
Padé approximant of type `[N−1/r]` is the sum of the Lambert double series `∑ a^(−ij)` over two strips, and the integer
linear form attached to its reduced value grows like `a^((3/π² + o(1))N²)`; a moving evaluation recovers Van Assche's
construction and the irrationality measure `2π²/(π² − 2)` of Bundschuh and Väänänen. For the squared-moment table of
`ζ_q(2)`, version 2 proves that for every `ε > 0` at most `O(log X)` rows `1 ≤ r ≤ N ≤ X` have reduced denominator
`log_a v ≤ (1 − ε)(N + 1)(r + 1)`. For the resolvent of paper 15 and
its companions at real critical orders `d` near 2, the Hankel determinants have the coefficient `2 − 1/d` of `r log r`,
so they determine the critical order. The paper claims no new irrationality measure.

### 22. The Padé table for geometrically receding poles

S. Litsey, *Strong asymptotics for the whole Padé table of functions with geometrically receding poles* (2026), Hexagon
preprint [`hexagon:2612.05575`](https://hexagonmath.org/2612.05575): LaTeX source and PDF in
[`paper-pade-geometric/`](paper-pade-geometric/) (`pade-geometric-poles-hexagon.tex` is the single-file version). This
paper has no Lean proof. Let `F(z) = ∑ w_i/(1 − x_i z)` with `x_(i+1)/x_i → q` and `w_(i+1)/w_i → b`, where
`0 < |q|, |b| < 1`, and let `D(z) = ∏ (1 − x_i z)`. Assuming `F(0) ≠ 0`, and in one critical case a condition on an
inverse-moment sum, the paper proves that the normalized Padé pairs of type `[m/r]` converge to `(FD, D)` locally
uniformly in the plane as `min(m, r) → ∞` along any path, with full degrees, exact contact and first error coefficient
of size `|q|^(mr + o(mr))`. The key step is a reciprocal partial fraction theorem: after a finite moment shift, `1/F` is
again in the class. On the rows, the displacement of each reciprocal pole from its node is an explicit product times a
constant from the Hahn–Exton `q`-Bessel function, uniformly in the shift, and far from the line set by the moment shift
every pole and zero is labeled by an explicit profile. Examples show that the rate and the inverse-moment condition are
sharp. For Pólya frequency series the convergence is due to Arms and Edrei. Applications include the Lambert-series
`q`-logarithm, Wynn's quotient `(αz; q)_∞/(z; q)_∞` and the resolvent of paper 15.

### 21. Which defects can Padé poles detect?

S. Litsey, *Which defects can Padé poles detect? Airy vacancies on slowly receding grids* (2026), Hexagon preprint
[`hexagon:2612.05574`](https://hexagonmath.org/2612.05574): LaTeX source and PDF in
[`paper-pade-slowgrids/`](paper-pade-slowgrids/) (`pade-slow-grids-hexagon.tex` is the single-file version). This paper
has no Lean proof. Let `F(z) = ∑ w_j/(1 − x_j z)` with positive weights decaying geometrically and positive nodes
`x_j` receding slowly, like `j^(−p)` or `(log j)^(−p)`. A constrained equilibrium problem gives a threshold `a`: the
reciprocal poles of the Padé approximants `[n+N−1/N]` locate the first `(a − ε)N` nodes with exponentially small error,
and a positive fraction of the later sites fails. For analytic data a multiple of the denominator near a moving edge is
a lattice-modulated combination of Airy functions; the empty cells converge to the zeros of `Ai`, and the first failure
lies a distance of order `N^(1/3)(log N)^(2/3)` before the edge. The paper determines how a tilt of the weights moves
the edge; shows that weight changes in a fixed Airy window give the zeros of a deformed Airy function, a determinantal
hole process that determines the change, and a deformed Tracy–Widom law for the largest hole; characterizes, by a
condition on Hankel determinants, the weights for which the local Airy formula holds up to an error `o(1)`; and, for
large shifts, separates a widening Airy edge, a Bessel transition and locking of the last poles to the last sites. The threshold and the
reciprocal grid `x_j = 1/j` without tilt first appeared in version 1 of paper 18.

### 20. The Feigenbaum fixed point at the ends of its parameters

S. Litsey, *The Feigenbaum fixed point at the ends of its parameters* (2026), Hexagon preprint
[`hexagon:2612.05228`](https://hexagonmath.org/2612.05228): LaTeX source and PDF in [`paper-two-ends/`](paper-two-ends/)
(`two-ends-hexagon.tex` is the single-file version). This paper has no Lean proof. It studies the period-doubling fixed point
as a function of its two parameters, the critical order `d` and the return period `p`. For every real order `d > 1` there
is exactly one doubling Epstein fixed point; these fixed points form one regular real-analytic curve over `1 < d < ∞`, the
marked eigenvalue is simple, and `δ` and `α` are real-analytic functions of the order (version 3). The proof excludes a
unit eigenvalue at every solution and counts solutions once; it does not use Borzenkov's computer-assisted branch on
`[2, 4]`, which agrees with it. The Feigenbaum constants `δ` and `α` are differentially algebraically independent functions
of the order, together with non-definability in the real exponential field, along the whole curve. As `d ↓ 1` the scale and the eigenvalue are convergent
series in a Lambert-`W` variable whose coefficients have exact denominators, and the physical germ has arbitrarily many
determinations with square-root branch points accumulating at 1. As `d → ∞` it gives Gevrey-one expansions in `1/d`; the
profile series diverges, and the Borel transforms of `q`, `1/q` and `δ` have a simple pole and a logarithmic branch at
the explicit first singularity `π²/(−log q_∞)`, so none of these series is Borel summable in the positive direction; the
paper determines all bank coefficients and the singular set on every sheet, which for `δ` is exactly the lattice
`t_*ℤ + i t_δℤ`. It also treats long returns, determines the Taylor radii of the marked readouts at periods three and four,
and bounds the number of algebraic points on the curve. The scripts in [`paper-two-ends/anc/`](paper-two-ends/anc/) check
the computer-assisted steps of the proofs with exact integer or ball arithmetic; `anc/README.md` maps each to its statement.

### 19. Period doubling over the p-adic numbers

S. Litsey, *Period doubling over the p-adic numbers* (2026), Hexagon preprint [`hexagon:2612.05211`](https://hexagonmath.org/2612.05211):
LaTeX source and PDF in [`paper-padic/`](paper-padic/) (`padic-period-doubling-hexagon.tex` is the single-file version). This
paper has no Lean proof and no computer-assisted step. For a prime `p` and critical order `d`, normalized fixed points of the
period-doubling renormalization equation over `ℂ_p` exist exactly when `p` divides `d`; there are then `p − 1` of them, permuted
simply transitively by the Galois group of `ℚ_p(ζ_p)`. Outside the normalized class the fixed points are countably infinite
and indexed by finite combinatorial labels, each giving one Galois orbit with a totally ramified coefficient field; those with
given norm invariants are computable, and membership in the set of scale valuations is decidable. The paper also classifies
the simple fixed points of each primitive period `m ≥ 3` for primes `p ≥ m` and large multiples `d` of `p`. At a normalized
fixed point the renormalization derivative has exactly two expanding eigenvalues, a superstable cascade converges at the rate
`δ`, the scale and the eigenvalues generate `ℚ_p(ζ_p)`, and the critical orbit closure is a binary adding machine with sharp
Hölder exponent `v_p(a) log₂ p`. Version 3 determines the free scalar at every prime `p` dividing `d`: the exact valuation
law of its coefficients, its radius `p^(−v_p(d) − p/(p²−1))`, divergence on the boundary circle, and its value at every
branch; it also gives exact valuations for small tails of the field tests and explains what OpenAI's p-adic Schanuel
theorem does and does not decide here.

### 18. Convergent subsequences of diagonal Padé approximants in the unit disk

S. Litsey, *Convergent subsequences of diagonal Padé approximants in the unit disk* (2026), Hexagon preprint
[`hexagon:2612.05210`](https://hexagonmath.org/2612.05210): LaTeX source and PDF in [`paper-pade/`](paper-pade/)
(`diagonal-pade-hexagon.tex` is the single-file version). This paper has no Lean proof. It constructs a function analytic
in the unit disk for which no finite list of diagonal subsequences converges at every point of the disk, disproving the
open-disk form of Baker's patchwork conjecture (Lubinsky's Conjecture 3.9). It disproves Conjecture 6.12 of Aptekarev,
Buslaev, Martínez-Finkelshtein and Suetin, which goes back to Stahl, by a power series holomorphic past the closed disk
whose diagonal Padé approximants keep at least `n/8192` poles in a fixed compact set, and it proves Lubinsky's Conjecture
3.10: every germ has a diagonal subsequence converging in planar measure on a fixed disk about the origin. Whether some
subsequence converges in capacity is equivalent to an asymptotic condition on finite Taylor jets that no bounded jet
decides, and for computable coefficients it is a `Π⁰₂`-complete question. For the Rogers–Ramanujan continued fraction at an
irrational angle `θ`, no diagonal subsequence converges uniformly on compact subsets of the disk, and the centered disks
that admit such a subsequence are those of radius at most an explicit `s_*(θ) < 1`. The results of version 1 on
geometrically receding poles, Padé heights and slowly receding grids are now papers 22, 23 and 21. Two certified
inequalities are reproduced by the scripts in [`paper-pade/anc/`](paper-pade/anc/).

### 17. How many renormalization levels determine the Feigenbaum fixed point

S. Litsey, *How many renormalization levels determine the Feigenbaum fixed point* (2026), Hexagon preprint
[`hexagon:2612.05045`](https://hexagonmath.org/2612.05045): LaTeX source and PDF in [`paper-inverse/`](paper-inverse/)
(`feigenbaum-levels-hexagon.tex` is the single-file version). This paper has no Lean proof. The inverse of the
period-doubling fixed point continues to a slit plane with square-root singularities at the powers `q^(−i)` of the
spatial scale. The paper proves that a real profile whose inverse has the same continuation and singularities at
`N` levels determines the profile, the scale and Feigenbaum's `δ` to within `exp(−Θ(F(N)))`, with sharp `F(N)` under
each size bound on the defect of the fixed-point equation, and shows that a size bound is necessary. Only the number of
observed levels matters: the full rate holds exactly when a positive proportion of the levels is observed. The same laws
hold at exact positions for every even critical order and every periodic point of the renormalization horseshoe. For
defects with prescribed Taylor supports, six powers are necessary and sufficient at three levels, and the least number of
powers that can leave an open set of scale pairs lies between `max{7, cN}` and `2N`; at four levels at most
`O(H^5 (1 + log H)^56)` of the seven-element subsets of `{1, …, H}` can do so. The proof uses Lanford's computer-assisted
enclosure of the fixed point, and the scripts in [`paper-inverse/anc/`](paper-inverse/anc/) reproduce every finite
certified computation.

### 16. Ax–Schanuel for inverse Böttcher coordinates

S. Litsey, *Ax–Schanuel for inverse Böttcher coordinates: pairs, curves and inputs that leave the disk* (2026), Hexagon
preprint [`hexagon:2612.05010`](https://hexagonmath.org/2612.05010): LaTeX source and PDF in
[`paper-ax-schanuel/`](paper-ax-schanuel/) (`ax-schanuel-bottcher-hexagon.tex` is the single-file version). This paper has no
Lean proof. Let `f` be a polynomial not conjugate to a power map or a Chebyshev polynomial, with inverse Böttcher
coordinate `Ψ`. The paper proves Saleh's Ax–Schanuel inequality for `Ψ` for every pair of inputs and every Julia set,
hence his conjecture in full for two inputs, and an exact transcendence-degree identity for inputs meromorphic on a
common Riemann surface that leave the unit disk. For algebraic input curves it proves Saleh's Ax–Lindemann conjecture
and his classification of bialgebraic curves without a locally connected hypothesis. As an application, a rational map
with the basin of infinity of `f` as a periodic Fatou component is a polynomial with the same Julia set; this corrects
the conclusion of a corollary of Saleh. For inputs that stay in the disk the inequality is equivalent to the full
one-parameter conjecture, which is open; the paper states it precisely and proves a rigidity theorem for functions with
algebraic rotations that satisfy the pair bound.

### 15. The spectrum of period-doubling renormalization

S. Litsey, *The poles of the resolvent of the Feigenbaum linearization* (2026), Hexagon preprint
[`hexagon:2612.04677`](https://hexagonmath.org/2612.04677): LaTeX source and PDF in
[`paper-resolvent/`](paper-resolvent/) (`resolvent-poles-hexagon.tex` is the single-file version). This paper has no
Lean proof. Let `T` be the derivative of the period-doubling renormalization operator at the quadratic Feigenbaum
fixed point, acting on even functions, and let `R(z) = [(I − zT)^(−1) 1](1)`, the generating function of the numbers
`d_m = (T^m 1)(1)`. The paper determines every pole of `R`: all are simple, and they are the reciprocals of the
expanding eigenvalue `δ`, of the powers `Q^j` of the coordinate eigenvalue, and of one negative eigenvalue `λ_(2l)` for
each `l ≥ 1`. Every nonzero eigenvalue of `T` is real, algebraically simple and visible in `R`; `λ_m` lies close to
`q^(m−1)` with explicit relative error, and the amplitudes at these poles have the sign of `(−1)^m` and are asymptotic
to an explicit constant times `q^(m−1) m^(−3/2)`. Certified intervals for `λ_2`, `λ_4` and `λ_6` are compared with
Varin's numerical table. Christiansen, Cvitanović and Rugh predicted the geometric tail and computed the leading
negative modes numerically in 1990, and the coordinate eigenvalues are Borzenkov's for an equivalent normalized
derivative; what is new here is the certified localization, the count and the visibility in `R`. The census persists at real critical orders `d` near 2, where the amplitudes decay like
`q_d^(m−1) m^(−(2−1/d))` and, at a rational order `d = A/B`, the powers `q_d^(tj)` with `t = lcm(2, A)` are exact
eigenvalues. The paper also proves that `R` is differentially independent at distinct dilations, and more generally at
any meromorphic inputs on a Riemann surface that each have a pole there: the derivatives of `R` at `s` distinct such
inputs have the maximal transcendence degree. The theorem on algebraic curves for the inverse `h` of the fixed point is
now in paper 10. Parts of the proof are computer-assisted, with integer and rational arithmetic only: the standalone
scripts in [`paper-resolvent/anc/`](paper-resolvent/anc/) reproduce every certified inequality, and `anc/README.md` maps
each inequality to its output line.

### 14. Units from postcritically finite parameters

S. Litsey, *On the rank of dynamical units from postcritically finite parameters* (2026), Hexagon preprint
[`hexagon:2612.04664`](https://hexagonmath.org/2612.04664): LaTeX source and PDF in
[`paper-units/`](paper-units/) (`dynamical-units-hexagon.tex` is the single-file version). This paper has no Lean
proof. For `f_c(z) = z^d + c`, let `U_N` be the group of units in the multiplicative group generated by the
differences of postcritically finite parameters whose critical orbit has at most `N` points. The paper proves
`d^(2N) ≪ rank U_N ≤ N² d^(2N)` for every `d ≥ 2`, and that the rank has exact order `N² d^(2N)` when `d` is a prime
power, so that a positive proportion of the differences are multiplicatively independent. The proof is local at a
prime dividing `d`: an Artin–Schreier computation shows that distinct clusters of nearby parameters carry distinct
spaces of characters of wild inertia, and a cross-ratio of differences sits at a `p`-adic distance that no root of
unity attains.

### 13. Poincaré functions at small arguments

S. Litsey, *Sharp algebraic approximation to values of Poincaré functions at small arguments* (2026), Hexagon preprint
[`hexagon:2612.04663`](https://hexagonmath.org/2612.04663): LaTeX source and PDF in [`paper-poincare/`](paper-poincare/) (`poincare-approximation-hexagon.tex` is the single-file version).
This paper has no Lean proof. Let `F` be the Poincaré function of a polynomial with algebraic coefficients at a
repelling fixed point with multiplier `λ`, and let `z` be a small algebraic number, at scale `L = −log|z|`. The paper
bounds from below the distance from `F(z)` to algebraic numbers of given degree and height, and constructs algebraic
numbers that attain the bound. Both statements hold at every scale for degrees up to about `√L`. For every budget
`W(L) = o(L)` they hold in a much wider range outside a set of scales of density zero. At every scale, either the wide
range holds or an explicit root of an auxiliary polynomial approximates `F(z)` unusually well, and conversely uniform
approximation of this kind would give the wide range. The paper gives no transcendence statement and explains why
Mahler's method, in the form of Becker's criterion, does not reach a fixed argument for Poincaré functions.

### 12. Böttcher values

S. Litsey, *A Lindemann-type measure for Böttcher values* (2026), Hexagon preprint [`hexagon:2612.04497`](https://hexagonmath.org/2612.04497): LaTeX source and PDF in
[`paper-bottcher/`](paper-bottcher/) (`bottcher-measure-hexagon.tex` is the single-file version). This paper has no
Lean proof. Let `f, g` be monic polynomials of a common degree `d ≥ 2` with algebraic coefficients, neither affinely
conjugate to a power map or a signed Chebyshev polynomial, and let `w, v` be values of their Böttcher coordinates at
algebraic points whose orbit pair escapes and is Zariski dense. The paper proves an effective lower bound for
`|w^m v^n − β|` over integers `m, n` and algebraic `β`, by Mahler's method and an effective escape estimate for orbits
of split polynomial maps along plane curves. The qualitative statement, multiplicative independence, is due to
Nguyen and to Xie; the measure is new. The paper extends the measure to `n` values and to maps of different degrees
with one active degree class. For the inverse coordinates at a common argument it bounds the order of a polynomial
relation with the optimal exponent, using Zorin's multiplicity estimate; this gives a value estimate only when the
argument is large compared with the relation. At a fixed algebraic argument `a`, every nonzero polynomial relation
between the inverse coordinates of two such maps at `a^(d^j)` has height at least `c d^(2j)` for large `j`, with no
restriction on its degree or its field of coefficients, by the dynamical Bogomolov theorem of Ghioca, Nguyen and Ye; for
`s` minimally dependent values the least degree and the height of a relation have the orders `d^((s−1)j)` and `d^(sj)`.
For positive rational powers of a Böttcher value it determines the algebraic values of the inverse coordinate and
bounds its distance to algebraic numbers. The exponents of the measure are far from optimal.

### 11. Unicritical parameters: sparse relations, heights and an effective Zilber–Pink theorem

S. Litsey, *Sparse relations, heights and an effective Zilber–Pink theorem for unicritical parameters* (2026), Hexagon preprint [`hexagon:2612.04496`](https://hexagonmath.org/2612.04496): LaTeX
source and PDF in [`paper-unicritical/`](paper-unicritical/) (`unicritical-parameters-hexagon.tex` is the single-file
version). This paper has no Lean proof. For quadratic postcritically finite parameters `c`, the differences of any
`k` of them are multiplicatively independent modulo torsion outside a finite computable set, for every `k`; for
singular moduli a special curve already occurs at six terms. The paper decides when a sparse sum of products of
powers of differences of parameters of `z^d + c` with small critical height can vanish, bounds such products from
below in height, and classifies the subvarieties of a product of parameter lines and dynamical lines that carry a
generic sequence of small points. These give an effective Zilber–Pink theorem for such products when the dynamical
lines are unrelated, for any nonexceptional polynomials with algebraic coefficients on the dynamical lines: the total
degree of the optimal subvarieties is bounded by a recursive function of the degree,
and they can be listed. In arbitrary degree the classification of subvarieties with a Zariski-dense set of postcritically finite points
also follows from the concurrent work of Ji and Xie together with earlier results; the proof here is independent. The qualitative statement is easy in this setting; the new content is the computable bound,
the small-height allowance and the listing. Consequences are a computable form of the DeMarco–Mavraki bound for
postcritically finite pairs on plane curves in every degree `d`, and the effective unrelated case of a conjecture of
Ghioca and Nguyen.

### 10. Hypertranscendence of the Feigenbaum fixed point

S. Litsey, *Hypertranscendence of the Feigenbaum fixed point* (2026), Hexagon preprint [`hexagon:2612.04495`](https://hexagonmath.org/2612.04495): LaTeX source and PDF in
[`paper-hypertranscendence/`](paper-hypertranscendence/) (`feigenbaum-hypertranscendence-hexagon.tex` is the
single-file version). This paper has no Lean proof. Let `g(x) = f(x²)` be the quadratic Feigenbaum fixed point of
period-doubling renormalization and `h` the branch of `f⁻¹` with `h(1) = 0`. The paper proves that `f`, `g` and `h`
satisfy no algebraic differential equation over the rational functions. More generally, all derivatives of
`f(Q^j z)`, `h(q^j z)` and of their first variations along the unstable direction of renormalization, for `j ∈ ℤ`,
are algebraically independent over `ℂ(z)`, where `q = g(1)` and `Q = q²`. The same holds for `f` at any finite set
of distinct nonzero dilations, and for the first variation at two dilations. On a branch of an irreducible algebraic
curve in `ℂ^n` through a point of `V^n`, where `V` is the slit plane on which `h` is univalent, the derivatives of `h`
at the distinct nonconstant coordinates are algebraically independent over the function field of the curve. The paper
also studies the free-scale family of Collet, Eckmann and Lanford,
with free scale `a` and critical order `d`: for every real `d > 1` the scale and the profile, with all their
`a`-derivatives, are algebraically independent, and all mixed partial derivatives of the scale in `a` and `d` are
algebraically independent over `ℂ(a, d)`. A computer-assisted proposition identifies the quadratic member of the
family with the physical fixed point; the script in [`paper-hypertranscendence/anc/`](paper-hypertranscendence/anc/)
verifies its inequalities in exact rational arithmetic. The paper says nothing about the
arithmetic of the Feigenbaum constants α and δ, whose irrationality remains open.

### 9. Reciprocal sums along integer quadratic orbits

S. Litsey, *Irrationality exponents of reciprocal sums along integer quadratic orbits* (2026), Hexagon preprint [`hexagon:2612.04480`](https://hexagonmath.org/2612.04480): LaTeX source and PDF
in [`paper-orbit-sums/`](paper-orbit-sums/) (`quadratic-orbit-sums-hexagon.tex` is the single-file version). This
paper has no Lean proof. The Python scripts in [`paper-orbit-sums/anc/`](paper-orbit-sums/anc/) reproduce the
finite exact computations that its proofs use as base cases, and their outputs are stored next to them.

Let `T(x) = x² + bx + c` with integers `b, c`, and let `a` be an integer whose orbit under `T` avoids `0` and tends
to infinity. The paper studies `S_T(a) = ∑_{n ≥ 0} 1/T^n(a)`, where `T^n` is the `n`-th iterate. Its rational
approximations come from the continued fraction of the Laurent series `G_T(x) = ∑ 1/T^n(x)`, and the exponent is
governed by the zeros of the Hankel determinants of `G_T`. The results:

- `S_T(a)` is rational only for `T = x² − x + 1`, where it equals `1/(a − 1)`.
- For every other `T`, `μ(S_T(a)) = 1 + ρ(T)`, where `ρ(T)` is the largest limiting ratio of consecutive orders
  of nonzero Hankel determinants of `G_T`. It depends only on `T` and is rational.
- The orbit of `0` is finite exactly when `c ∈ {0, −b − 1, −b, −1}` or `T = x² − 2`.

| Number | μ | New | Other bound |
|---|---|---|---|
| `S_T(a)`, `T = x² − x` or `x² + x − 1` | `= 3` | known, recovered here | `= 3` (Duverney–Shiokawa) |
| `S_T(a)`, `T = (x − 1)²` or `x² − x − 1` | `= 12/5` | exact exponent | none |
| `S_T(a)`, `T = (x − 1)(x − 3)` | `= 48/23` | exact exponent | none |
| `S_T(a)`, `T = (x − 1)(x + 2)` | `= 68/33` | exact exponent | none |
| `S_T(a)`, every other `T` | `≤ 72/25` | uniform measure | finite measures for such series (Duverney 2001) |
| `S_T(a)`, orbit of `0` infinite | `≤ 10752/4609 < 7/3` | uniform measure | finite measures for such series (Duverney 2001) |
| `S_T(a)`, `T = x² + bx`, `b ≠ −1` | `= 2` | exact exponent | none |
| `S_T(a)`, `T = (x − 1)(x + b + 1)`, `b ≥ 2` | `= 2` | exact exponent | none |
| `S_T(a)`, an odd prime divides `b` and `c + 2` (e.g. `x² + 1`, `x² − 2`) | `= 2` | exact exponent | none |
| `S_T(a)`, `T = x² + c`, every `c` | `= 2` | exact exponent, completing Krisman's cases | `= 2` for most `c` (Krisman) |
| `S_T(a)`, a prime divides `b` and `c` | `= 2` | known | `= 2` (Krisman) |

The paper conjectures `μ = 2` for every other `T`. The open cases are `(x − 1)(x + b + 1)` for `b = −3` and
`b ≤ −5`, `x² + bx − 1` for `|b| ≥ 2`, where the conjecture is equivalent to the nonvanishing of every Hankel
determinant, and the maps with infinite orbit of `0`.

Earlier results: D. Duverney and I. Shiokawa proved exponent 3 for the sums
related to Cahen's constant (Monatsh. Math. 2020, doi:10.1007/s00605-019-01335-0), and S. Krisman proved exponent
2 when a prime divides `b` and `c`, among other cases (Hexagon preprint 2612.01211).

### 8. Gamma values at rational points

S. Litsey, *Irrationality exponents of Gamma values at rational points* (2026), Hexagon preprint [`hexagon:2612.01831`](https://hexagonmath.org/2612.01831): LaTeX source and
PDF in [`paper-gamma/`](paper-gamma/) (`gamma-values-exponents-hexagon.tex` is the single-file version). This paper has
no Lean proof of its own. It derives its bounds from OpenAI's Lean theorem of 12 December 2026 that every irrational
real element of the field generated by iterated integrals on smooth affine curves has irrationality exponent 2, and
from OpenAI's Lean theorems on Gamma values modulo Kontsevich–Zagier periods (`KZ.Gamma.Lower`, `KZ.Extension.degree`).
Beta values are periods of Fermat curves, so for a product `ξ = α ∏ Γ(x_i)^(m_i)` of Gamma values at rational points
the power `ξ^n` lies in that field, where `n` is the denominator of `s = ∑ m_i x_i`. If `s` is not an integer, `ξ` is
transcendental by OpenAI's theorems, and the paper proves `μ(ξ) ≤ 2n`. If `s` is an integer and `ξ` is irrational,
`μ(ξ) = 2`. In particular `μ(Γ(x)) ≤ 2q` for every rational non-integer `x` with reduced denominator `q`. The
transcendence of `Γ(x)` itself is OpenAI's. These bounds are
not effective.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `Γ(x)`, `x ∈ ℚ ∖ ℤ` with reduced denominator `q` | `2q` | first measure except at `1/3`, `2/3`, `1/4`, `3/4` | see the rows below |
| `Γ(1/4)`, `Γ(3/4)` | 8 | improved measure | 6.762·10²⁰ (Du), 7.02·10²⁰ (Basu, Lean), 10¹⁴³ (Bruiltet) |
| `Γ(1/3)`, `Γ(2/3)` | 6 | improved measure | 3.19·10²⁰ (Basu, Lean), 10¹⁵¹ (Bruiltet) |
| `Γ(1/6)`, `Γ(5/6)` | 12 | first measure | none |
| `√π` | 4 | immediate from `μ(π) = 2` | none |
| `B(x, y)`, `x, y ∈ ℚ ∖ ℤ`, `x + y ∉ ℤ≤0` | exponent 2 | exact exponent, apart from the cases on the right | denominators 2, 3, 4, 6: multiples of `π` or of real periods of CM elliptic curves (Chudnovsky); symmetric `B(a/b, a/b)` (Kadlec) |
| `α ϖ^n`, `n ≥ 2`, `α` real algebraic; e.g. `Γ(1/4)⁴/π = 8ϖ²` | exponent 2 | exact exponent | `C n log 2n` (Chudnovsky) |
| the lemniscate constant `ϖ`, `Γ(1/3)³/π` | exponent 2 | known, recovered here | exponent 2 (Chudnovsky; Anand, Lean) |

# Archive: irrationality exponents (papers 1 to 7)

Let `G = ∑_{j ≥ 0} (−1)^j / (2j+1)^2` be Catalan's
constant and `L₋₃ = L(2, χ₋₃) = ∑_{k ≥ 0} (1/(3k+1)^2 − 1/(3k+2)^2)` the Calegari–Dimitrov–Tang constant.

## OpenAI's theorem on curve periods

On 12 December 2026 OpenAI proved in Lean that every irrational real number in the field generated over the
algebraic numbers by iterated integrals along paths with algebraic endpoints on smooth affine curves has
irrationality exponent exactly 2 (`OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent` in
[openai/math](https://github.com/openai/math)). Every number in papers 1 to 7 lies in this field: `G`, `L₋₃`,
`ψ′(a/q)`, `π²`, `ζ(3)`, `ζ(5)` and `Li₂(a/b)` are iterated integrals on the projective line minus finitely many
points. So every measure in papers 1 to 7 is superseded by μ = 2, and the tables below record what these papers
proved before that theorem. Where papers 2, 5 and 6 give the first proof that a number is irrational, that proof
remains, and together with OpenAI's theorem it gives exponent 2 for that number.

## Results

The best bound that papers 1 to 7 prove for each constant, all superseded by OpenAI's theorem above. Papers 6 and 7 supersede every bound of papers 1 and 2.
The column *Lean* names the Lake project: the root project on Lean `v4.35.0-rc2`, or [`lean-4.37/`](lean-4.37/)
on Lean `v4.37.0-rc1`. In the plane rows `u` and `v` are rationals, and `1 ≤ a ≤ 4`. The last column gives the best
bound from other work that we know.

| Number | μ ≤ | Paper | Lean | Other bound |
|---|---|---|---|---|
| `G` | 238.9791 | 7 | `lean-4.37/` | 267.58 (Petersen, Lean-verified), 280.59 (Carreira) |
| `G ± 5π²/48` | 18.856 | 6 | `lean-4.37/` | none |
| `24G ± 13π²/6` | 247.841 | 6 | `lean-4.37/` | none |
| `L₋₃` | 12.839 | 6 | `lean-4.37/` | 24781 (Calegari–Dimitrov–Tang) |
| `u L₋₃ + v π²`, `u ≠ 0` | 16.720 | 6 | `lean-4.37/` | 24781 |
| `L₋₃ ± π²/9` | 8.649 | 6 | `lean-4.37/` | 24781 |
| `L₋₃ ± 2π²/27`, `L₋₃ ± π²/27`, `L₋₃ ± π²/18` | 12.047, 12.831, 15.507 | 6 | `lean-4.37/` | 24781 |
| `ψ′(1/6)`, `ψ′(5/6)` | 16.614 | 6 | `lean-4.37/` | 24781 |
| `u ψ′(a/5) + v π²`, `u ≠ 0` | 669.271 | 6 | `lean-4.37/` | none |
| `ψ′(a/5) − π²/6` | 15.607 | 6 | `lean-4.37/` | none |
| `4ψ′(a/5) − π²`, `3ψ′(a/5) − 7π²/6`, `ψ′(a/5) − π²/2` | 87.443, 89.342, 414.642 | 6 | `lean-4.37/` | none |
| `ψ′(a/7) − π²/6`, `1 ≤ a ≤ 6` | 43.937 | 6 | `lean-4.37/` | none |
| `u ζ(3) + v π²`, `uv ≠ 0` | 149.965 | 6 | `lean-4.37/` | none (irrational by Q. Tang) |
| `ζ(5)` | 87 | 3 | root | 171 (Giraudin) |
| `a ζ(3) + b π⁴`, nonzero rationals `a, b` | 27.49 | 4 | root | 66.3 (Leibtag et al.) |
| `(a ζ(3) + b π⁴)/(c ζ(3) + d π⁴)`, `ad − bc ≠ 0` | 35.35 | 4 | root | none (irrational by Lai) |
| `Li₂(a/b)`, `0 < 2\|a\| ≤ b`, where the certified decay exceeds the denominator rate | see paper 5 | 5 | root | see paper 5 |

## Papers 3 to 7

Each table lists the theorems of one paper. The column *New* says what the theorem adds: an **improved measure**
for a number already known to be irrational and to have a measure, a **first measure** for a number known to be
irrational, or a **first proof of irrationality**. The last column gives the best bound from other work that we
know. Papers 1 and 2 are listed at the end, under [Earlier papers](#earlier-papers).

### 7. Catalan's constant below 239

S. Litsey, *An irrationality measure for Catalan's constant below 239* (2026), Hexagon preprint [`hexagon:2612.01200`](https://hexagonmath.org/2612.01200): LaTeX source and PDF in
[`paper-g239/`](paper-g239/) (`catalan-measure-239-hexagon.tex` is the single-file version). The Lean proof is in
the self-contained Lean 4.37 project [`lean-4.37/`](lean-4.37/). The paper keeps OpenAI's determinants and the
construction of paper 1, with the design `(58, 35/4, 3, 21/4, 15/4)`, and proves the three conditions of a measure
in new ways: the denominators by one closed-form integral for every design, nonvanishing at every rational near
`G` by a reduction modulo 1429 and the Chebotarev density theorem, and the decay by a Riemann–Hilbert problem
solved by a four-sheeted algebraic curve.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `G` | 238.9791 | improved measure | 267.58 (Petersen, Lean-verified), 280.59 (Carreira, not formalized) |

The same method gives μ(G) ≤ 238.5225 for a design of stride 32. That bound rests on a paper proof with numerical
evidence and is not formalized.

### 6. Löwner determinants with moving poles

S. Litsey, *Löwner determinants with moving poles and irrationality measures* (2026): LaTeX source and PDF in
[`paper-moving-lowner/`](paper-moving-lowner/) (`moving-lowner-hexagon.tex` is the single-file version), Hexagon preprint
[`hexagon:2612.00901`](https://hexagonmath.org/2612.00901). The Lean
proof is in the self-contained Lean 4.37 project [`lean-4.37/`](lean-4.37/). The poles of the digamma functions of
paper 2 move in proportion to the size of the matrix. Here `u` and `v` are rationals, not both zero. The paper also
proves that `1`, `π²` and `ψ′(a/5)` are linearly independent over the rationals for `1 ≤ a ≤ 4`.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `u ψ′(a/5) + v π²`, `u ≠ 0` | 669.271 | first proof of irrationality | none |
| `4ψ′(a/5) − π²` | 87.443 | first proof of irrationality | none |
| `3ψ′(a/5) − 7π²/6` | 89.342 | first proof of irrationality | none |
| `ψ′(a/5) − π²/2` | 414.642 | first proof of irrationality | none |
| `ψ′(a/5) − π²/6` | 15.607 | improved measure | 23.7756 (paper 2) |
| `ψ′(a/7) − π²/6` | 43.937 | improved measure | 1806.1719 (paper 2) |
| `24G ± 13π²/6` | 247.841 | first proof of irrationality | none |
| `G ± 5π²/48` | 18.856 | improved measure | 31.1973 (paper 2) |
| `u L₋₃ + v π²` | 16.720 | improved measure | 20.6622 (paper 2), 24781 (Calegari–Dimitrov–Tang) |
| `L₋₃` | 12.839 | improved measure | 13.6839 (paper 2), 24781 |
| `L₋₃ ± π²/9` | 8.649 | improved measure | 9.4913 (paper 2), 24781 |
| `L₋₃ ± 2π²/27` | 12.047 | improved measure | 14 (paper 2), 24781 |
| `L₋₃ ± π²/27` | 12.831 | improved measure | 15.359 (paper 2), 24781 |
| `L₋₃ ± π²/18` | 15.507 | improved measure | 17.492 (paper 2), 24781 |
| `ψ′(1/6)`, `ψ′(5/6)` | 16.614 | improved measure | 20.6622 (paper 2), 24781 |
| `u ζ(3) + v π²`, `uv ≠ 0` | 149.965 | improved measure | 335.20 (paper 2) |

The multiples of `ψ′(a/5) − π²/6` in the first row were known to be irrational by paper 2. The same method gives
μ(π²) ≤ 5.895, μ(ζ(3)) ≤ 5.654 and μ(u ζ(3) + v π⁴) ≤ 53.661. These are weaker than known bounds:
4.532870 for `π²` (Davidson), 4.612067 for `ζ(3)` (Davidson and Raja), and, for `v ≠ 0`, 27.49 in paper 4.

### 3. ζ(5)

S. Litsey, *An irrationality measure for ζ(5)* (2026), Hexagon preprint [`hexagon:2611.00841`](https://hexagonmath.org/2611.00841): LaTeX source and PDF in [`paper-zeta5/`](paper-zeta5/)
(`zeta5-measure-hexagon.tex` is the single-file version). The proof uses Fauzan's Hankel determinants.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `ζ(5)` | 87 | improved measure | 171 (Giraudin) |

### 4. The plane of ζ(3) and π⁴

S. Litsey, *Irrationality measures for aζ(3) + bπ⁴ and ζ(3)/π⁴* (2026), Hexagon preprint [`hexagon:2611.00847`](https://hexagonmath.org/2611.00847): LaTeX source and PDF in
[`paper-lai/`](paper-lai/) (`lai-measure-hexagon.tex` is the single-file version). The proof uses Lai's Hankel
determinants. It is the third plane of paper 2. On its two axes the numbers are rational multiples of `ζ(3)`
or of `π⁴`, whose known measures are smaller: 5.4197 (Leibtag et al.) and 12.5109 (Marcovecchio and Zudilin). The new bound is for the points off the axes.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `a ζ(3) + b π⁴`, nonzero rationals `a, b` | 27.49 | improved measure | 66.3 (Leibtag et al.) |
| `(a ζ(3) + b π⁴)/(c ζ(3) + d π⁴)`, rationals with `ad − bc ≠ 0` | 35.35 | first measure | none (irrational by Lai) |

### 5. Dilogarithms of rational numbers

S. Litsey, *Irrationality measures for dilogarithms of rational numbers* (2026), Hexagon preprint [`hexagon:2611.00848`](https://hexagonmath.org/2611.00848): LaTeX source and PDF in
[`paper-li2/`](paper-li2/). The proof uses Tang's Hankel determinants for `Li₂`. One theorem covers every
`Li₂(a/b)` with coprime `a, b` and `0 < 2|a| ≤ b` at which the certified decay exceeds the denominator rate.
Examples:

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `Li₂(1/2)` | 228.26 | first measure | none (irrational by Tang; Zhang) |
| `Li₂(1/3)`, `Li₂(1/4)`, `Li₂(1/5)` | 21.52, 15.16, 12.90 | first measures | none (irrational by Liu; Prellberg) |
| `Li₂(−1/2)`, `Li₂(−1/3)`, `Li₂(−1/4)` | 13.92, 11.89, 10.98 | first measures | none (irrational by Liu; Prellberg) |
| `Li₂(1/6)` | 11.72 | improved measure | 783.29 (Rhin–Viola) |
| `Li₂(1/20)` | 9.36 | improved measure | 11.94 (Rhin–Viola) |
| `Li₂(−1/5)` | 10.37 | improved measure | 62.69 (Rhin–Viola) |

The theorem also gives finite measures for every reduced `2/b` with odd `b ≥ 13` and every reduced `−2/b`
with odd `b ≥ 11`. In the domain `0 < |a/b| ≤ 1/2`, this leaves four positive and three negative
arguments with reduced absolute numerator 2 outside these ranges.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `Li₂(−2/11)`, `Li₂(−2/13)`, `Li₂(−2/15)` | 110.29, 65.00, 49.03 | first proofs of irrationality | none |
| `Li₂(2/13)`, `Li₂(2/15)` | 2408.00, 127.11 | first measures | none (irrational by Liu; Tan–Zhang) |
| `Li₂(−3/50)`, `Li₂(4/167)`, `Li₂(−4/177)` | 12,476.00, 14,121.72, 7,834.47 | first proofs of irrationality | none (below Tan–Zhang's thresholds 60, 168, 178) |

The paper gives the witness entries for these bounds and the full comparison for `±1/k`, `k ≤ 20`, against
Hata and Rhin–Viola. The earlier ranges are in [Liu's formalization](https://github.com/siqiliu-tsinghua/Li2Rational)
and [Tan–Zhang, Table 1](https://arxiv.org/html/2611.01066v1).

## The statements

Each Lean statement has the form `|x − p/q| > q^(−μ)` for every integer `p` and every sufficiently large
integer `q`, and so implies that `x` is irrational. The plane theorems take the coefficients as arguments.
All proofs are kernel-checked in Lean and use only the axioms `propext`, `Quot.sound` and `Classical.choice`.
The challenge files contain only statement specifications over Mathlib, with intentional `sorry` placeholders.
The solution files supply the proofs independently; their axiom checks do not permit `sorryAx`.

## Other results in the literature

Papers 1, 2, 6 and 7 build on OpenAI's proof that `G` is irrational ([openai/math](https://github.com/openai/math);
preprint dated September 24, 2026, released October 6, 2026), and the proofs of papers 1 and 7 also build on
its Lean formalization.

- For `G`, M. Petersen obtained μ(G) ≤ 267.58 with a Lean-verified proof that refines paper 1
  ([Big O Speedrun board](https://bigospeedrun.com/other/catalan), read 10 December 2026), and M. C. S. Carreira
  obtained μ(G) ≤ 280.59 with a computer-assisted certificate that is not formalized
  ([doi:10.5281/zenodo.24042950](https://doi.org/10.5281/zenodo.24042950), Section 7).
- The proof of μ(G) ≤ 270 uses two Lean files of C. Davis
  ([1337isnot1337/catalan-constant](https://github.com/1337isnot1337/catalan-constant), commit `3c45153`,
  Apache License 2.0), `GeneralNodalWeights` and `NodalRootDeletion`, which bound the weights of nodal polynomials. They are ported
  unchanged into [`CatalanMeasure/GenD/Signed/Davis/`](CatalanMeasure/GenD/Signed/Davis/); the other 31 ported
  files are in `archive/` and are not part of the build. See [`NOTICE`](NOTICE) and `PROVENANCE.json` there.
- For `L₋₃` and its rational linear combinations with `π²`, Calegari, Dimitrov and Tang give
  24781 (arXiv:2510.04156, Theorem 5.1 and the remark after it).
- We know of no earlier irrationality result for `G ± 5π²/48`, `ψ′(a/5) − ζ(2)` or `ψ′(a/7) − ζ(2)`.
- For `ζ(5)`, A. Fauzan proved irrationality and μ(ζ(5)) ≤ 260
  ([doi:10.5281/zenodo.22826419](https://doi.org/10.5281/zenodo.22826419)), and D. N. Giraudin obtained
  μ(ζ(5)) ≤ 171 under the hypotheses of Fauzan's paper (arXiv:2611.01708). Fauzan's irrationality proof was
  formalized in Lean by M. Firsching ([mo271/Zeta5](https://github.com/mo271/Zeta5)) and by A. Fasten
  ([realazthat/zeta5-lean2](https://github.com/realazthat/zeta5-lean2)).
- For `a ζ(3) + b π⁴`, L. Lai proved that `1`, `ζ(3)` and `π⁴` are linearly independent over the rationals
  (arXiv:2610.06838), so `ζ(3)/π⁴` is irrational. E. Leibtag, H. Barkan, R. Kalisch, S. Weinbaum, M. Shalyt and
  I. Kaminer gave another proof and proved μ(a ζ(3) + b π⁴) < 66.3 for all rationals a, b, not both zero
  (arXiv:2610.27799).


## What to read

| File | Content |
|---|---|
| [`Challenge.lean`](Challenge.lean), [`ChallengeHybrid.lean`](ChallengeHybrid.lean), [`ChallengeZeta5.lean`](ChallengeZeta5.lean), [`ChallengeLai.lean`](ChallengeLai.lean) | the thirty-one statements, using Mathlib only, with the constants written as series: μ(G) ≤ 270 in `Challenge.lean` (namespace `CatalanIrrationalityMeasure`), twenty-six in `ChallengeHybrid.lean` (namespace `TrigammaDifferences`), μ(ζ(5)) ≤ 87 in `ChallengeZeta5.lean` (namespace `Zeta5IrrationalityMeasure`) and the three Lai measures in `ChallengeLai.lean` (namespace `LaiIrrationalityMeasure`). This is the whole trusted statement surface |
| [`Solution.lean`](Solution.lean), [`SolutionHybrid.lean`](SolutionHybrid.lean), [`SolutionZeta5.lean`](SolutionZeta5.lean), [`SolutionLai.lean`](SolutionLai.lean) | their proofs, each file ending with `#print axioms` for its theorems |
| [`comparator.json`](comparator.json), [`comparator-hybrid.json`](comparator-hybrid.json), [`comparator-zeta5.json`](comparator-zeta5.json), [`comparator-lai.json`](comparator-lai.json) | configurations for `lake comparator`, stating that each `Solution` file proves exactly the statements of its `Challenge` file with the three permitted axioms. The `comparator` job of the CI workflow [`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs [`scripts/verify-comparator.sh`](scripts/verify-comparator.sh) on `comparator.json`, with Lean's kernel and the NanoDa kernel bundled with the toolchain, the two kernels Palomar requires; the manually dispatched workflow [`comparator-timing.yml`](.github/workflows/comparator-timing.yml) times the same check with each external kernel separately. `comparator-hybrid.json`, `comparator-zeta5.json` and `comparator-lai.json` are not run in CI. The proofs are kernel-checked; μ(G) ≤ 270 has not been run through `lake comparator` |
| [`CatalanMeasure/GenD/`](CatalanMeasure/GenD/) | the proof of μ(G) ≤ 270 |
| [`CatalanCore/Uniform/`](CatalanCore/Uniform/) | the proofs of the plane theorems and the other measures |
| [`CatalanCore/Zeta5/`](CatalanCore/Zeta5/) | the proof of μ(ζ(5)) ≤ 87 |
| [`CatalanCore/Lai/`](CatalanCore/Lai/) | the proofs of the two Lai measures |
| [`lean-4.37/`](lean-4.37/) | papers 6 and 7: a separate Lake project on Lean `v4.37.0-rc1`, the toolchain of the Tau Ceti library, with its own challenge, solution, comparator and metadata files for each paper. The root `lake build` does not build it |
| [`formalization.yaml`](formalization.yaml), [`formalization-hybrid.yaml`](formalization-hybrid.yaml), [`formalization-zeta5.yaml`](formalization-zeta5.yaml), [`formalization-lai.yaml`](formalization-lai.yaml) | provenance, authorship, automation and scope |

## Catalan's constant: μ(G) ≤ 238.9791

The design `(58, 35/4, 3, 21/4, 15/4)` is taken at sizes `N` divisible by 4: the determinant has size `58N` and,
as a polynomial in the constant, degree at most `211N/4`. The proof combines three parts, each proved for every
design and then evaluated at this one.

- **Denominators.** A lower bound for the corank modulo each prime, valid for every design, is summed over the
  primes by the prime number theorem. The sum is an integral that is evaluated in closed form. For this design
  the denominator exponent is less than `6461.151039` in units of `N²`.
- **Nonvanishing.** Three polynomials of degree 211 attached to the design have squarefree reductions without
  roots modulo 1429. The Chebotarev density theorem then gives, in every window of sizes, a prime `p` such that
  the determinant of size `N = 4p` does not vanish at a given rational near `G`, with no condition relating `p`
  to the denominator.
- **Decay.** The determinant is the solution of a 4×4 Riemann–Hilbert problem. Local solutions at the ends and
  at the hard edge, a compactness argument and a vanishing lemma for the limit problem bound it through a
  four-sheeted algebraic curve, whose rate and heights are certified by kernel-checked rational arithmetic. The
  decay rate is `6519.75127` on the neighbourhood `|x − G| ≤ e^(−265.483 N)`.

The criterion then gives `μ(G) ≤ 265.483 · (211/4) / 58.600231 < 238.9791`. In Lean the theorem is
`CatalanCore.Uniform.Root.G239.catalan_measure` in
[`lean-4.37/CatalanCore/Uniform/Root/G239/Decay.lean`](lean-4.37/CatalanCore/Uniform/Root/G239/Decay.lean), and the
public theorem is `CatalanBelow239.catalan_irrationalityMeasure`. See [`lean-4.37/README.md`](lean-4.37/README.md).

## ζ(5): μ(ζ(5)) ≤ 87

Fauzan's determinants are Hankel determinants of a rational functional with poles at the negative integer
squares, of size `37n` at scale `K = 40n`, and affine in the constant. A measure needs three estimates
beyond his irrationality proof.

- **Denominators.** A signed primitive-cost bound at every prime, with a rational normaliser, and a
  parity gain at the inner primes, where the reduction of the leading forms modulo `p` has a radical of
  computable dimension. Summed with the weighted prime number theorem, the content is at most
  `1.288003 K²`.
- **Decay near ζ(5).** Andreief's identity and a lower bound for a logarithmic energy, from an explicit
  comparison measure whose potential has a closed form, give decay at least `1.38500086 K²` on a
  neighbourhood of `ζ(5)`. The inequality on the support is checked on a cover of 110 cells.
- **Nonvanishing near ζ(5).** A bound for the eigenvalues of the matrix pencil gives the norm exponent
  `9.07427`.

The exponent is `(37/40)·9.07427/(1.38500086 − 1.288003) = 839369975/9699786 < 86.535`. The proof is in
[`CatalanCore/Zeta5/`](CatalanCore/Zeta5/); the theorem is
`CatalanCore.Zeta5.Data.Public.zeta5_irrationalityMeasure_87`, and the public theorem is
`Zeta5IrrationalityMeasure.zeta5_irrationalityMeasure_87`. Fauzan's construction is adapted from
M. Firsching's formalization ([mo271/Zeta5](https://github.com/mo271/Zeta5), commit `7fe7367`, Apache License
2.0) in [`CatalanCore/Zeta5/Port/`](CatalanCore/Zeta5/Port/); see [`NOTICE`](NOTICE), item 5.

## The plane of ζ(3) and π⁴: μ(a ζ(3) + b π⁴) ≤ 27.49 and μ(ζ(3)/π⁴) ≤ 35.35

This is the third plane of the second paper. Off the two axes, the bound 27.49
replaces that paper's 72.726.

Lai's determinants `J_n(a, b, X)` are Hankel determinants of a functional built from the simultaneous
approximations of Zudilin and of Dauguet and Zudilin. After a rational normalisation they are polynomials in
`X` with integer coefficients, of degree at most `3n`, and they are small at `X = a ζ(3) + b π⁴/90`. They are
used unchanged. For the ratio, `q³ⁿ J_n(1, −p/q, 0) = J_n(q, −p, 0)`, so the
coefficient grows with `q`, and every estimate must be uniform in the direction `(a, b)`.

- **Decay on a neighbourhood.** Lai writes the functional as an integral over a vertical line. A positive
  measure of mass 3 in the complex plane and an upper bound for its field on an admissible contour bound
  `|J_n|` by an energy, uniformly in `(a, b)`. Moving `X` adds atoms at the negative integers, controlled by
  the potential on the negative axis. The measure lives on two segments, with density against the arcsine
  law an explicit square, so its potentials have closed forms through the Joukowski map. The inequality is
  checked on 40 cells. This gives `D = 33.4401` and the neighbourhood exponent `ρ = 42.94856306`.
- **Denominators.** At every prime `√(8n) < p < 3n` an exact law improves Lai's bound for the `p`-adic
  valuation by two integers. They come from a rank bound for a reduced Gram form modulo `p` and from a basis
  whose roots are shifted by multiples of `p`, with a cancellation modulo `p²`. Similar bases treat
  `3n < p ≤ 6n`. The law is piecewise affine in `n/p`, and its integral against the primes has a closed form
  in logarithms by Gauss's digamma theorem. This gives `Λ = 28.68723663`.
- **Nonvanishing in a band.** For every prime `ℓ` with `8n/3 < ℓ < 3n − 1`, outside the finite set
  `{2, 3, 5, 13, 24359}`, `J_n(a, b, X) ≠ 0` at every point with `b` an `ℓ`-adic unit and `v_ℓ(X) ≥ −3`
  (`B83Main.b83_nonvanishing`). The paper also shows that the valuation is exactly `−21n + 7ℓ − 7`; that refinement
  is outside the formal proof. So the prime is good for every size `n` in an interval and for every
  direction. The reduced Gram matrix is block triangular. The integral blocks are small matrices of constants,
  with determinants `−2²·13²·24359` and `2¹⁵`. The half-integral block is, modulo `ℓ`, the Hankel matrix of the
  functional `xᵉ ↦ e·B_{e−1}` against the cube of a falling factorial. Faulhaber's formula and four sums of
  harmonic numbers give this reduction. Its determinant is an explicit product of factorial ratios, the norms of
  Wilson polynomials, with all prime factors below `ℓ`. It is proved by finite algebra: a Pearson equation, a
  Beta-type evaluation, Gram–Schmidt and the Pfaff–Saalschütz summation.
- **Nonvanishing at prime-tied sizes.** Lai's auxiliary-prime argument is extended to every rational `X` whose
  denominator is not divisible by `ℓ⁴`, and to the ratio direction. A second family of primes, `3ℓ = 7n + 1` and
  `3ℓ = 7n + 2`, gives exact nonvanishing: the reduction modulo `ℓ` is a determinant of size 1 or 2 of power sums
  over `𝔽_ℓ`.
- **Criterion.** The prime number theorem in progressions and an inclusion–exclusion count over the classes
  of primes turn nonvanishing into a measure. Each family of primes is good for the sizes in an interval of
  slopes, a line for Lai's primes and the two lines, and the band `8n/3 < ℓ < 3n` for the new family. The
  exponent is `ρ(3/(D − Λ) + β)`, with `β = 7/800` for the plane and `β = 9593/50000` for the ratio.

The Lean plane theorem writes the number as `a ζ(3) + b ζ(4)`, with `ζ(4) = π⁴/90` and integers `a, b`,
`b ≠ 0`. Scaling by a nonzero rational does not change μ, so
it covers every rational point off the axes. A rational Möbius map changes no irrationality exponent, so the
bound 35.35 also holds for every ratio `(a ζ(3) + b π⁴)/(c ζ(3) + d π⁴)` with `ad − bc ≠ 0`.
The proof is in [`CatalanCore/Lai/`](CatalanCore/Lai/), with general lemmas in
`CatalanCore/Content/`, `CatalanCore/Decay/`, `CatalanCore/NT/`, `CatalanCore/Measure/TiedNV.lean`,
`CatalanCore/Tools/Joukowski.lean`. The theorem is
`CatalanCore.Lai.lai_roots_of`, and the public theorems are `LaiIrrationalityMeasure.lai_plane_measure_27_49` and
`LaiIrrationalityMeasure.lai_ratio_measure_35_35`.

## Dilogarithms: μ(Li₂(a/b))

For coprime integers `a, b` with `0 < 2|a| ≤ b`, let `t = log(b/|a|)` and
`c(a, b) = 28 log 2 − (9/2) log 3 − 139/12 + (8/3) log b − 6 log|a| − (9/4) log|b − a|`. If `D` is a decay value of the
certified node table at `(ρ, sign a, t)` and `η = D + c(a, b) > 0`, then `μ(Li₂(a/b)) ≤ ρ·max(2/η, 39/98)`.

- **Denominators.** A bound for the valuation at every prime of the common denominator of Tang's
  determinant polynomials gives the rate `c(a, b)`. The medium primes contribute the closed form 28 log 2 − (9/2) log 3 − 181/12,
  an infinite sum of cell integrals evaluated by partial fractions; Liu's construction reaches the smaller
  constant 72/25 by a certified table.
- **Decay on a neighbourhood.** Dual bounds for a logarithmic energy are certified at 419 entries of a node
  table, on 151 lattice and 268 bent contours, by interval arithmetic checked in the kernel. Interpolation and
  transport make them uniform in `t`.
- **Nonvanishing.** Reduction modulo primes in a band, with the type constants checked modulo 12, gives
  nonvanishing at enough sizes. A counting criterion turns it into the measure.

The proof is in [`CatalanCore/Li2/`](CatalanCore/Li2/), with the ported files of Tang's formalization in
`CatalanCore/Li2/Port/`. The theorem is `CatalanCore.Li2.li2_measure_general`, and the public theorem is
`Li2IrrationalityMeasure.li2_measure_general` in `SolutionLi2.lean`. The Mathlib-only [`ChallengeLi2.lean`](ChallengeLi2.lean) spells out the
37 nodes and 419 decay entries as exact literals. On Linux with bubblewrap, run
`PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator-li2.json` to compare the statement and replay the proof
with Lean and NanoDa.

## Earlier papers

Papers 6 and 7 supersede every bound of papers 1 and 2. Their Lean proofs remain in the root project.

### 1. Catalan's constant (superseded by paper 7)

S. Litsey, *An irrationality measure for Catalan's constant* (2026): LaTeX source and PDF in [`paper/`](paper/)
(`catalan-measure-hexagon.tex` is the single-file version), Hexagon preprint
[`hexagon:2610.00187`](https://hexagonmath.org/2610.00187). The proof refines OpenAI's proof that `G` is irrational.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `G` | 270 | improved measure | 280.59 (Carreira, not formalized) |

### 2. Löwner determinants (superseded by paper 6)

S. Litsey, *Irrationality measures from Löwner determinants* (2026): LaTeX source and PDF in
[`paper-trigamma/`](paper-trigamma/) (`trigamma-irrationality-hexagon.tex` is the single-file version), Hexagon
preprint [`hexagon:2610.00401`](https://hexagonmath.org/2610.00401). In the plane rows `a` and `b` are rationals,
not both zero, and `k` is prime to the denominator.

| Number | μ ≤ | New | Other bound |
|---|---|---|---|
| `a L₋₃ + b π²` | 20.6622 | improved measure | 24781 (Calegari–Dimitrov–Tang) |
| `L₋₃` | 13.6839 | improved measure | 24781 |
| `L₋₃ ± π²/9` | 9.4913 | improved measure | 24781 |
| `L₋₃ ± 2π²/27` | 14 | improved measure | 24781 |
| `L₋₃ ± π²/27` | 15.359 | improved measure | 24781 |
| `L₋₃ ± π²/18` | 17.492 | improved measure | 24781 |
| `a ζ(3) + b π²` | 335.20 | first measure | none (irrational by Q. Tang) |
| `G ± 5π²/48` | 31.1973 | first proof of irrationality | none |
| `ψ′(k/5) − π²/6` | 23.7756 | first proof of irrationality | none |
| `ψ′(k/7) − π²/6` | 1806.1719 | first proof of irrationality | none |

Here `ψ′(x) = ∑_{n ≥ 0} 1/(n+x)^2` is the trigamma function. Paper 6 improves every bound in this table.
For completeness the paper also proves
μ(ζ(3)) ≤ 6.0382, μ(π²) ≤ 6.5214 and μ(a ζ(3) + b π⁴) ≤ 72.726. These are weaker than known bounds: for `ζ(3)`
and `π²` those of Leibtag et al., and on the plane of `ζ(3)` and `π⁴` the bound of paper 4.

### Catalan's constant: μ(G) ≤ 270

OpenAI's proof compares, for a determinant whose entries are linear forms in `1` and `G`, a lower bound
coming from its denominators with an upper bound coming from an integral representation. The construction
depends on five integer parameters `(n₀, b₀, q₀, g₀, h₀)`, a *design*, and the arguments are carried out
for an arbitrary design, except for the numerical data. The design used is `(58, 9, 3, 5, 3)`: the
determinant has size `58N`, and as a polynomial in the constant it has degree at most `53N`.

- **Corank modulo p.** At a prime `p` each unit of corank of the matrix of rational parts lowers the
  denominator by a factor `p`. Closed formulas, proved for every design with antisymmetric row
  combinations, a reflection formula for Chebyshev polynomials modulo `p` and the relation
  `(1 − X)^p = 1 − X^p`, bound the corank on a range of large primes. All these kernels come from one
  counting inequality: a space of row combinations, with a few linear conditions that make every entry
  of the combined row vanish modulo `p`. On the remaining intervals of primes the inequality is applied to
  every constant subspace at once. Only upper bounds for ranks are then needed, and these come from forced
  intersections of row spaces. Together they give a piecewise linear profile whose area, at least
  `22.0607` in units of `N²`, is the gain in the denominators.
- **A bound for the row determinant.** OpenAI's integrand contains a determinant `det L` of size `n` that
  the energy method bounds by `e^(O(n log n))`. A phase inequality for Pick matrices shows that `det L` loses only a
  factor `499ⁿ` when the weight `−5` of the positive nodes is replaced by `0`, as soon as one phase
  statistic of the nodes is large enough. The proof interpolates the data of a singular Pick matrix by a
  finite Blaschke product and follows its argument along an arc of the unit circle. The statistic is large
  on every configuration close to the maximum of OpenAI's energy, and OpenAI's bound suffices on the
  others. With weight `0` the determinant factors through two Gram determinants. Fischer's inequality and
  a finite Andréief identity bound it by two logarithmic gases, one in the plane and one in the Joukowski
  coordinate, and tangent inequalities against fixed reference measures bound the gases. This adds `24.64`
  in units of `N²` to the decay rate.
- **The neighbourhood of G.** A quadrature formula with `53N` nodes extends the bound to
  `|x − G| ≤ e^(−ρN)` with `ρ = 278.376313578`. The nodes are Chebyshev nodes of 106 short intervals with
  dyadic end points, and their Lagrange polynomials are bounded by the Green functions of the intervals.
  The cost is paid column by column. The weight of each replaced column and its generalized Vandermonde
  factor are bounded together. A weighted Hadamard inequality with the parameter `ζ = 3/4` makes the
  dependence on the column cancel, and one contour of radius `3/4` serves all columns, by concavity along
  the circle. The part of the weight that depends on the node is bounded by a chord table and carried into
  the energy bound as an external field.
- **Criterion.** For large `N` the integer polynomials obtained by clearing denominators are at most
  `e^(−ηN²)` on that neighbourhood, with `η = 54.68745`. A criterion with a free lower end of the window
  of primes, which uses the largest prime of the window whose square does not divide `b`, gives
  `|G − a/b| > b^(−270)`. Its last condition reads `270 > dρ/(η − 4dδ) = 269.78696…` with `d = 53` and
  `δ = 2.9·10⁻⁷`. The prime number theorem enters through the denominators and the choice of the prime.

The energy estimates use trial sequences whose generating functions are logarithmic potentials of point
charges near the edges of the support of the extremal measure. When some columns are prescribed, the trial
sequences move linearly with the fraction of prescribed columns, so their fields are bounded by chords
between two end points. The fields are bounded by isolating the critical points and by covers by cells, as
kernel-checked rational inequalities. The reference measures of
the row determinant are piecewise uniform on finitely many cells, completed by auxiliary measures on 16
circles. Their fields are bounded by polynomial majorants, and each majorant by an exact sum of squares
identity between Chebyshev series.

In Lean, `CatalanMeasure/GenD/` is the design-generic layer: the denominators, the closed formulas
(`t_rank`, `u_rank`, `u6_rank_closed`, `s_rank`), the nonvanishing, the real place (`Analytic/`, `Cert/`)
and the criterion. `GenD/Uniform/W/` contains the counting inequality (`w_core`).
`GenD/Signed/Count/` applies it to every constant subspace and assembles the profile (`Count.LedgerContent.content`).
`GenD/DesignInstance/` holds the first-field and positivity certificates of the design. `GenD/Signed/`
holds the column costs (`BinomVandermonde`, `Keyhole`), the determinant comparison (`PickDet`, `PhysicalPick`)
and Davis's two lemmas on the weights of nodal polynomials (`Davis/`). `GenD/Signed/RouteI/` holds the
quadrature nodes and the rest of the row determinant bound: the interval nodes and the chord table
(`IntervalNodes`, `IntervalNodesData`, `ChordTable`, `ChordTableData`), the contour bound for the weights
(`HCirc`), the phase theorem (`PhaseHoleProof`), the Gram and log-gas bounds (`CompletedGasTangent`), the
reference measures and their fields (`CapSourceData`, `CapFields`), the certificates of the bounds
(`RowCert/`, `ColCert/`, `Ang*`, `GasEnergy*`, `OrdHf`), the moving trial sequences (`ShiftG*`) and the
assembly (`T4Instance`, `T4Leaf*`, `TerminalC`). The generic valuation theorems of the construction are in
`CatalanMeasure/Parametric/`. The theorem is
`CatalanMeasure.GenD.Signed.RouteI.Measure270.catalan_irrationalityMeasure_270` in
[`Measure270.lean`](CatalanMeasure/GenD/Signed/RouteI/Measure270.lean), and the public theorem is
`CatalanIrrationalityMeasure.catalan_irrationalityMeasure_270`.

### The Löwner-determinant measures

The second paper proves measures on three planes of constants and at special points of them. The first plane is
the rational span of `L₋₃` and `π²`, the second that of `ζ(3)` and `π²`, and the third that of `ζ(3)` and `π⁴`.
The irrationality of the numbers on them was proved by other methods: by Calegari, Dimitrov and Tang for the
first plane, by Q. Tang for the second and by Lai for the third. On the third plane the paper proves 72.726 for
all rationals `a, b`, not both zero. This is weaker than the bound 66.3 of Leibtag et al. and than the fourth
paper's 27.49 off the axes. The third plane is included because its function has a pole of order three. Every
bound of the paper is in the table below.

Let `ψ` be the digamma function and `ψ′(x) = ∑_{n ≥ 0} 1/(n+x)^2` the trigamma function, so that
`ψ′(1) = ζ(2) = π²/6`. The approximations are determinants of rectangular Löwner matrices, the matrices of divided differences, of
a rational combination of digamma functions `ψ(z + s)` and their derivatives at integer nodes: a common
block of `r` nodes, which carries the variable, and an interleaved border of about `cr/2` row nodes and
`cr/2` column nodes, where `c` is the only parameter of the geometry.

When the combination is a difference of two digamma functions, the constant is a difference of trigamma
values. For `0 < s < t ≤ 1` put `Ψ(s, t) = ψ′(s) − ψ′(t)`. Many of the numbers in the table below are, up to
rational factors, values of `Ψ`:

```text
Ψ(1/4, 1) = 8 (G + 5π²/48),          Ψ(3/4, 1) = −8 (G − 5π²/48),
Ψ(1/3, 1) = (9/2) (L₋₃ + π²/9),      Ψ(2/3, 1) = −(9/2) (L₋₃ − π²/9),
Ψ(1/3, 2/3) = 9 L₋₃,                 Ψ(a/q, 1) = ψ′(a/q) − ζ(2),
Ψ(1/6, 1/3) = 18 (L₋₃ + 2π²/27),     Ψ(2/3, 5/6) = 18 (L₋₃ − 2π²/27),
Ψ(1/3, 1/2) = (9/2) (L₋₃ + π²/27),   Ψ(1/2, 2/3) = (9/2) (L₋₃ − π²/27).
```

With `s, t` in `{1/6, 1/3, 1/2, 2/3, 5/6, 1}`, every `Ψ(s, t)` lies in the first plane, the rational span of
`L₋₃` and `π²` modulo the rationals. The second plane is the rational span of `ζ(3)` and `π²`; it
contains `ψ″(1) = −2ζ(3)`. A general point of the first plane needs three digamma terms, and `ζ(3)` comes from
`ψ′(z + 1)` itself, so not every number here is a single value of `Ψ`.

Three estimates are proved once, for every frame.


- **Content.** As in the arithmetic method of Rhin and Viola, the `p`-adic valuation of the common
  denominator is bounded prime by prime, by a finite list of local bounds: assignment problems with
  explicit potentials, the rank of the reduction modulo `p` of a rescaled matrix, and windows of the
  border free of poles, where the reduction is translation invariant (for the small primes, which meet
  the border several times, the windows are read modulo `p`). Each is an explicit integer expression in
  the scale, the border, the prime and the first poles of the frame modulo `p`. One theorem turns a
  finite table of affine pieces, checked by comparisons of rational numbers, into the bound
  `(Λ + o(1)) r²` for the logarithm of the denominator, using the prime number theorem in arithmetic
  progressions; the same table serves every shift with the same denominator `q`.
- **Nonvanishing.** By Hermite interpolation in characteristic zero, after deleting a bounded number of
  common nodes (at most 64), some member of the family is nonzero at any given rational point. No prime
  is involved.
- **Decay.** Andréief's identity for the row and column nodes, with Cauchy determinants, reduces the size
  of the determinant to a discrete logarithmic energy. A lower bound for this energy comes from a
  comparison measure on finitely many segments, through the conditional positive definiteness of the
  logarithmic kernel, and is verified on a finite cover by cells in exact rational arithmetic. The result
  is `|P(x)| ≤ e^(−(D − o(1)) r²)` for `|x − ξ| ≤ e^(−γr)`.

Together they give `μ ≤ γ/(D − Λ)`:

| number | (s, t) | c | Λ | D | γ | γ/(D − Λ) | μ ≤ |
|---|---|---|---|---|---|---|---|
| a L₋₃ + b π² | first plane | 1/6 | 3.2227428 | 3.5503512 | 6.7690926 | 20.66214 | 20.6622 |
| L₋₃ ± 2π²/27 | (1/6, 1/3), (2/3, 5/6) | 1/6 | 3.0668400 | 3.5503512 | 6.7690926 | 13.99987 | 14 |
| L₋₃ ± π²/27 | (1/3, 1/2), (1/2, 2/3) | 1/6 | 3.1096062 | 3.5503512 | 6.7690926 | 15.35830 | 15.359 |
| L₋₃ ± π²/18 | first plane | 1/4 | 3.4140176 | 3.8109776 | 6.9434368 | 17.49153 | 17.492 |
| a ζ(3) + b π² | second plane | 6/41 | 3.4768376 | 3.4982052 | 7.1600631 | 335.0886 | 335.20 |
| ζ(3) | ψ′(z + 1) | 3/10 | 2.9128390 | 3.9790633 | 6.4345402 | 6.034884 | 6.0382 |
| a ζ(3) + b π⁴ | third plane | 13/100 | 3.3496421 | 3.4456170 | 6.9798542 | 72.7259 | 72.726 |
| G ± 5π²/48 | (1/4, 1), (3/4, 1) | 1/5 | 3.5149036 | 3.7453322 | 7.1887383 | 31.19724 | 31.1973 |
| L₋₃ | (1/3, 2/3) | 1/2 | 4.0959278 | 4.6442402 | 7.5030223 | 13.68385 | 13.6839 |
| L₋₃ ± π²/9 | (1/3, 1), (2/3, 1) | 3/10 | 3.3104458 | 4.0295805 | 6.8255087 | 9.491278 | 9.4913 |
| ψ′(a/5) − π²/6 | (a/5, 1) | 2/9 | 3.5128488 | 3.8141613 | 7.1638755 | 23.77556 | 23.7756 |
| ψ′(a/7) − π²/6 | (a/7, 1) | 1/6 | 3.6391158643 | 3.6432250312 | 7.4218615374 | 1806.172 | 1806.1719 |
| π² | (1/2, 1) | 3/10 | 2.9923824 | 3.9790633 | 6.4345402 | 6.521399 | 6.5214 |

Here `Λ` is the content constant, `D` the decay constant and `γ` the window constant. They are the
rational numbers of the formal proof, rounded outward (`Λ` and `γ` up, `D` down); the column
`γ/(D − Λ)` is the exact quotient, rounded up. The last column is the bound stated in Lean. The row for π² uses `Ψ(1/2, 1) = π²/3`. The bounds for `ζ(3)`,
`π²` and the third plane are weaker than the known bounds and are included for completeness.

The shared results are in `CatalanCore/Uniform/` (namespace `CatalanCore.Uniform`): the content theorem
`Content.BankShared.Check.hasScaledContent_of_check`, and its form for frames with several first poles,
`Content.BankShared.KTerm.hasScaledContent_of_kcheck`; the rank bound
`Content.BankShared.TwoTerm.LP2HypW.gle` and the window bound
`Content.BankShared.TwoTerm.Pre.prefix_gle`; the third-order bound at the primes where the border of the
matrix wraps around, `Content.UFSimple.WrapPrefixCheck.catValid_prefix_full`; the selection theorem `BlockGeom.hasNV0`; the decay theorem
`Decay.AltDecay.altGeom_hasScaledDecay`; and the deduction `measure_of_family_nv0_even`. They also use
modules from the rest of `CatalanCore/` and from `CatalanFrames/` and `CatalanLambda/` (among them the
frames, Cauchy determinants and Andréief's identity). The data of each family are in
`CatalanCore/Uniform/Bank/`.

#### The first plane

The plane theorem is proved once for all rationals `a, b`, not both zero. Each point `a L₋₃ + b π²` with
`a ≠ 0` is the constant of a frame `(a', b', c')` of three digamma terms with `a' + b' + c' = 0`, on one of two
supports; the point `a = 0` uses a frame of weight zero. All frames share one decay cover. Their content is
one instance of the periodic content theorem `Content.BankShared.KTerm.Periodic.hasScaledContent_of_periodic`:
a base cell certified once covers every translate. The data are in `Bank/Plane1/`; the theorem is
`CatalanCore.Uniform.Bank.Plane1.plane_point_ab`, and the public theorem `TrigammaDifferences.plane1_measure`.

#### Special points of the first plane

At `L₋₃ ± 2π²/27`, `± π²/27` and `± π²/18` the frames `(2, −1, −1)`, `(1, −2, 1)` and `(4, −3, −1)` admit
further local bounds, from the rank of the reduction modulo `p` in an assignment form. At a boundary between
two types of these bounds, the bound used near the boundary is the largest over the few configurations
that occur there; that these configurations are all that occur is proved for every prime by linear integer
arithmetic. The decay cover is the plane's. The data are in `Bank/Plane1/Dips/`; the theorem is
`CatalanCore.Uniform.Bank.Plane1.Dips.dip_point`, and the public theorems are
`TrigammaDifferences.dip_2_27_plus_measure`, `dip_2_27_minus_measure`, `dip_1_27_plus_measure`,
`dip_1_27_minus_measure`, `dip_1_18_plus_measure` and `dip_1_18_minus_measure`.

#### The second plane

The plane theorem is proved once for all rationals `a, b`, not both zero, from Löwner families over one geometry
with `c = 6/41` and one decay cover. Its content is again an instance of the periodic content theorem; the
two ends `a = 0` and `b = 0` are one-term data on the same cover. The data are in `Bank/Plane2/`; the theorem is
`CatalanCore.Uniform.Bank.Plane2.plane2_point_ab_of_content`, and the public theorem
`TrigammaDifferences.plane2_measure`.

#### The third plane

The whole rational plane `a ζ(3) + b π⁴` uses `c = 13/100` and a coefficient-independent periodic
content table: 26 base cells on one period of 1/θ, three translated strips of them and 29 head pieces. The full-period bound applies without requiring a coefficient numerator to
be a unit. Together with the checked decay cover it gives the exact quotient `72.7258056646… < 72.726`.
The line `b = 0` uses the stronger ζ(3) bound. The content, decay and point proofs are in `Bank/Plane3/`;
the public theorem is `TrigammaDifferences.plane3_measure`. The plane theorem includes π⁴.

#### ζ(3)

The function is `ψ′(z + 1)`, on the geometry of `π²` with `c = 3/10`, with its own local bounds. The theorem is
`CatalanCore.Uniform.Bank.Plane2.zeta3_measure_le`, and the public theorem `TrigammaDifferences.zeta3_measure`.
The bound `6.0382` is weaker than the known bounds for `μ(ζ(3))`.

#### G ± 5π²/48

The shifts `1/4` and `3/4`, with `ψ′(1/4) = π² + 8G` and `ψ′(3/4) = π² − 8G`. The two shifts exchange the
two classes of primes modulo 4, so they have the same content constant, and one decay certificate serves
both. The frame, the decay cover and the nonvanishing are in `Bank/Fourths/`, the content table in
`Bank/FourthsContent/`. The theorem is `CatalanCore.Uniform.Bank.FourthsContent.Level3Bound.lambda_measure`,
whose Boolean argument selects the sign; the public theorems are `TrigammaDifferences.lambda_minus_measure`
and `TrigammaDifferences.lambda_plus_measure` (the names refer to `λ± = G/2 ± 5π²/96`, so that
`G ± 5π²/48 = 2λ±`).

#### L₋₃

The frame is `−⅓ ψ(z + ⅓) + ½ ψ(z + ½) − ⅙ ψ(z + 1)`, with `c = 1/2`. It has three digamma terms, so the
local bounds at a prime `p` involve two first poles; on each class of primes modulo 6 both are affine in
one index, and the content theorem applies with `q` replaced by 6. The content constant is
`Λ = 4.09592776731…`, and `γ/(D − Λ) = 13.683844… < 13.6839`. The content is in `Bank/Chi3/KContent/`
(`chi3_k_content`), the decay in `Bank/Chi3New/` (`chi3_decay`) with its cover in `Bank/Chi3/Cover/`, and
the theorem is `CatalanCore.Uniform.Bank.Chi3.KContent.chi3_measure_L2_k`; the public theorem is
`TrigammaDifferences.chi3_measure`.

#### L₋₃ ± π²/9

The shifts `1/3` and `2/3`, with `ψ′(1/3) = 2π²/3 + 9L₋₃/2` and `ψ′(2/3) = 2π²/3 − 9L₋₃/2`.
The content table uses the primes in the classes modulo 6. The data are in `Bank/Thirds/` and
`Bank/ThirdsContent/`; the theorems are `CatalanCore.Uniform.Bank.ThirdsContent.Level3Bound.thirds_plus_measure`
and `thirds_minus_measure`, and the public theorems `TrigammaDifferences.chi3_plus_pi2_measure` and
`TrigammaDifferences.chi3_minus_pi2_measure`.

#### ψ′(a/5) − π²/6

For `1 ≤ a ≤ 4`, `ψ′(a/5) − ζ(2)` is a rational linear combination of the values `L(2, χ)` for the
Dirichlet characters `χ` modulo 5. The four shifts share one content table, indexed by the four root
classes of the primes, and one decay certificate. The data are in `Bank/Fifths/` and
`Bank/FifthsContent/`; the theorems are `CatalanCore.Uniform.Bank.FifthsContent.Level3Bound.fifths1_measure`,
…, `fifths4_measure`, and the public theorems `TrigammaDifferences.fifths1_measure`, …,
`TrigammaDifferences.fifths4_measure`.

#### ψ′(a/7) − π²/6

For `1 ≤ a ≤ 6`, likewise a combination of the values `L(2, χ)`, `χ` modulo 7, and of `π²`, with six root
classes. Here `D − Λ` is about `4.1·10⁻³`, and the exponent is correspondingly large. The data are in
`Bank/Sevenths/` and `Bank/SeventhsContent/`; the theorem is
`CatalanCore.Uniform.Bank.SeventhsContent.Level3Bound.sevenths_measure`, whose argument is `a − 1` in `Fin 6`,
and the public theorems are `TrigammaDifferences.sevenths1_measure`, …,
`TrigammaDifferences.sevenths6_measure`.

#### π²

The shift `1/2`, with `Ψ(1/2, 1) = π²/3`. The data are in `Bank/Halves/` and `Bank/HalvesContent/`; the
theorem is `CatalanCore.Uniform.Bank.HalvesContent.Bound.pi2_measure`, and the public theorem is
`TrigammaDifferences.pi2_measure`. The bound `6.5214` is weaker than the known bounds for `μ(π²)`.

## Kernel-checked certificates

All numerical bounds are ordinary kernel-checked rational and integer computations (`decide +kernel`;
no `native_decide`): for paper 1, the inverses of the base matrices modulo 1009, the trial sequences, the
reference measures and their bounds, and the rank data; for the trigamma differences, the content tables and the cell
covers of the decay certificates; for paper 7, the rate and heights of the algebraic curve, the
root checks along its paths and the nonvanishing reductions modulo 1429; for `ζ(5)`, the 110 decay cells and the energy constant; for Lai's plane, the
40 decay cells, the energy and the content tables. The certificate data were computed with floating-point optimisation and
interval arithmetic (Arb), which are not trusted: Lean rechecks every inequality.
Large certificates are split into many small declarations with explicit intermediate values, chained by
general lemmas, and integer recurrences whose values are divisible by large powers of 2, such as the
Chebyshev and Clenshaw recurrences, are checked on the quotients by those powers. The scripts that
generated the data of papers 1 to 5 are in [`scripts/`](scripts/); the authoritative proof data are the Lean
source literals.

## Vendored code

Palomar requires Lean v4.35.0-rc2 or later, and every imported file must use Lean's module
system. OpenAI's repository is pinned to Lean v4.34.1 and does not use modules, so 479 files of
OpenAI's formalization (from commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb` of
[openai/math](https://github.com/openai/math)) and the 10 files that OpenAI adds to
PrimeNumberTheoremAnd are copied into `OAI/` and `PrimeNumberTheoremAnd/`. Each was converted to a
module and adjusted for the newer Lean and Mathlib (see [`PORTING.md`](PORTING.md)). The proof of
μ(G) ≤ 270 imports 117 of the files in `OAI/` and all 10 in `PrimeNumberTheoremAnd/`; the proofs for the
trigamma differences import no file of `OAI/` and, for the Wiener–Ikehara theorem, 9 of the files in
`PrimeNumberTheoremAnd/`. In 37 point-evaluation files of OpenAI's certificate, which the theorems above do not import,
the comparison constants are given to seven digits (the computations are unchanged; see `NOTICE`).
Licences and attributions are in [`NOTICE`](NOTICE); all of this code is under the Apache License 2.0.

The directory `archive/` holds Lean modules that the theorems above do not import. It is not part of
the default build and is not used by any proof above.

## Building and checking

You need [elan](https://github.com/leanprover/elan) and several GiB of free disk.

```text
lake exe cache get
python3 scripts/check-lean-sources.py
lake build
ruby scripts/validate-formalization.rb
ruby scripts/validate-formalization.rb formalization-hybrid.yaml
ruby scripts/validate-formalization.rb formalization-zeta5.yaml
ruby scripts/validate-formalization.rb formalization-lai.yaml
ruby scripts/validate-formalization.rb formalization-li2.yaml
./scripts/verify-comparator.sh
```

`lake build` builds the five solution files of the root project. The numerical checks can use several GiB per
Lean process; use a small worker count (for example `LEAN_NUM_THREADS=2`) on memory-constrained machines. The
comparator script checks `comparator.json`; it needs Linux and `bwrap` (bubblewrap).

Papers 6 and 7 are built separately, in their own project:

```text
cd lean-4.37
lake exe cache get
lake build
ruby ../scripts/validate-formalization.rb formalization-catalan.yaml
ruby ../scripts/validate-formalization.rb formalization-moving-lowner.yaml
```

# About this repository

## Authorship and use of AI

The mathematics, the Lean formalization, the certificate generators and the text were produced by AI systems at the request of the author, who posed the problems, directed the work and is responsible for it: Claude Opus 5.5, Claude Sonnet 5.5, Claude Haiku 5.5 and Claude Fable 5.2 (Anthropic), running in Claude Code, and GPT-6.1 Sol, GPT-6.2 Sol, GPT-6.2 Astra and GPT-6.3 Astra (OpenAI), running in Codex. The underlying irrationality proof for G and its Lean formalization are OpenAI's, as is the vendored code described above. The construction and irrationality proof for ζ(5) are Fauzan's, and the ported formalization of his construction is Firsching's. The determinants and the independence proof for `a ζ(3) + b π⁴` are Lai's. The determinant family for `Li₂` and its formalization are Tang's.

## Submission

This repository follows the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
Submissions to the registry go through the form at https://submit.palomar-registry.org/.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
