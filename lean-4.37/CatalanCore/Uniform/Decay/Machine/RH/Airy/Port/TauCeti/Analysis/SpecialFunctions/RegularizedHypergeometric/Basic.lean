/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/- Selected declarations carried from Tau Ceti (https://github.com/TauCetiProject/TauCeti),
revision c30e47e9292789d0adcc1e8e491a42a13bafa15a, file TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Basic.lean.
Only the namespace, the imports and the set of retained declarations differ from upstream.
Apache License 2.0; see Port/LICENSE and TAU-CETI.md. -/

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib
public import Mathlib
public import Mathlib
public import Mathlib
public import Mathlib
public import Mathlib

/-!
# Regularized hypergeometric functions `₀F₁` and `₂F₁`

Mathlib defines the regularized hypergeometric function `Complex.regularizedHGFun a b` as the sum
of its power series. This file records that series as a `HasSum` statement, develops the
function `₀F₁(; b; z) = ∑ zⁿ / (n! Γ(b + n))` (`a = 0`, `b = {b}`) underlying the Bessel and Airy
functions, and establishes the unit-disk calculus, parameter-shift relations, first-order
contiguous-derivative relations, and joint analyticity of the regularized Gaussian function
`Complex.regularizedGaussHGFun a b c z = ∑ (a)ₙ (b)ₙ zⁿ / (n! Γ(c + n))`.

For every complex `b`, Mathlib provides the contiguous relation
`₀F₁(; b; z) = b ₀F₁(; b + 1; z) + z ₀F₁(; b + 2; z)`.
For every pair of complex parameters `a`, `b`, the product `₀F₁(; a; z) ₀F₁(; b; z)` expands as
an everywhere convergent power series with coefficients
`(a + b + n - 1)_n / (n! Γ(a + n) Γ(b + n))`, valid without pole exclusions on `a` or `b`.
For real `b` and real `y` the value is real, given by the real series `∑ yⁿ / (n! Γ(b + n))`;
it is jointly continuous in `(b, y)` and has derivative `₀F₁(; b + 1; y)` in `y`.
Conjugating both `b` and `z` conjugates the value, so for real `b` the function commutes with
complex conjugation. For `y ≥ 0` all terms after the first are nonnegative when `b > -1`, so
`₀F₁(; b; y) ≥ 1 / Γ(b)`, which is positive when `b > 0`.
Likewise, on the open unit disk `‖z‖ < 1`, `Complex.regularizedGaussHGFun a b c` evaluates to
`(Gamma c)⁻¹` at `z = 0`, is analytic in `z`, has derivative
`a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z`, satisfies the classical first-order
parameter-shift and derivative-contiguous relations, and is jointly analytic in `(a, b, c, z)`.
Because `1 / Γ` vanishes at the poles of `Γ`, none of these statements needs a pole-avoidance
hypothesis on the lower parameter.
For general parameter multisets, an upper parameter `-n` makes every coefficient of index greater
than `n` vanish, so the series terminates and the function is a polynomial of degree at most `n`,
with no condition on the lower parameters.

## Main results

* `Complex.hasSum_regularizedHGFun_of_mem_eball`,
  `Complex.summable_norm_regularizedHGFun_of_mem_eball` — `HasSum` and absolute convergence on the
  formal convergence ball of `regularizedHGFunSeries`.
* `Complex.hasSum_regularizedHGFun` — the power series of `regularizedHGFun a b` converges to it
  everywhere when `a.card ≤ b.card`, absolutely by `Complex.summable_norm_regularizedHGFun`.
* `Complex.differentiable_regularizedHGFun_of_card_le` — `regularizedHGFun a b` is entire when
  `a.card ≤ b.card`, and `Complex.hasSum_deriv_regularizedHGFun` expresses its derivative as the
  termwise differentiated series.
* `Complex.hasDerivAt_regularizedHGFun_zero_singleton` — the derivative of `₀F₁(; b; z)` is
  `₀F₁(; b + 1; z)`, the `a = 0`, `b = {b}` case of Mathlib's `Complex.hasDerivAt_regularizedHGFun`.
* `Complex.regularizedHGFun_of_zero_mem` — when `0 ∈ a`, `regularizedHGFun a b` is constant and
  equals `(b.map Gamma).prod⁻¹`.
* `Complex.hasSum_regularizedHGFun_of_card_eq_add_one`,
  `Complex.summable_norm_regularizedHGFun_of_card_eq_add_one` — unit-disk `HasSum` and absolute
  convergence when `a.card = b.card + 1`.
* `Complex.hasSum_regularizedGaussHGFun`, `Complex.summable_norm_regularizedGaussHGFun` —
  the power series of `regularizedGaussHGFun a b c` converges to it (and absolutely) on the open
  unit disk `‖z‖ < 1`.
* `Complex.regularizedHGFunCoeff_one_singleton` — the coefficients `1 / Γ(b + n)` of the Kummer
  function `𝐌(1, b, z) = ∑ zⁿ / Γ(b + n)`.
* `Complex.sum_regularizedHGFunCoeff_zero_singleton_mul` and
  `Complex.hasSum_regularizedHGFun_zero_singleton_mul` — the Cauchy product series of
  `₀F₁(; a; z) ₀F₁(; b; z)`, absolutely convergent by
  `Complex.summable_norm_regularizedHGFun_zero_singleton_mul`.
* `Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re` — the real series of `₀F₁` at real
  arguments, with Cauchy product `Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re_mul`.
* `Complex.regularizedHGFun_zero_singleton_conj` — `₀F₁(; conj b; conj z) = conj ₀F₁(; b; z)`,
  and `Complex.regularizedHGFun_zero_ofReal_singleton_conj` for real `b`.
* `Complex.inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re`,
  `Complex.regularizedHGFun_zero_singleton_ofReal_re_pos` — for `y ≥ 0`, `₀F₁(; b; y) ≥ 1 / Γ(b)`
  when `b > -1`, and `₀F₁(; b; y) > 0` when `b > 0`.
* `Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re` — joint continuity in `(b, y)`.
* `Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re` — the derivative in `y`.
* `Complex.hasSum_regularizedHGFun_of_neg_natCast_mem`,
  `Complex.regularizedHGFun_eq_sum_range_of_neg_natCast_mem`,
  `Complex.exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem` — if an upper parameter is a
  nonpositive integer `-n`, the series terminates, converges at every `z`, and is a polynomial of
  degree at most `n`.
* `Complex.regularizedGaussHGFun_zero`, `Complex.regularizedGaussHGFun_zero_left`,
  `Complex.regularizedGaussHGFun_zero_right`, `Complex.coeff_regularizedGaussHGFunSeries_zero` —
  origin and zero-parameter values `(Gamma c)⁻¹`.
* `Complex.hasSum_regularizedGaussHGFun_neg_natCast`,
  `Complex.regularizedGaussHGFun_neg_natCast_eq_sum`, `Complex.regularizedGaussHGFun_neg_natCast`,
  `Complex.regularizedGaussHGFun_neg_natCast_succ_eq_sub`,
  `Complex.regularizedGaussHGFun_neg_natCast_succ_eq_add` — all-argument `HasSum`, finite-sum
  formulas (regularized form of DLMF 15.2.4), and parameter-lowering recurrences for
  `regularizedGaussHGFun (-n) b c z`.
* `Complex.hasFPowerSeriesOnBall_regularizedGaussHGFun`, `Complex.analyticAt_regularizedGaussHGFun`,
  `Complex.analyticOnNhd_regularizedGaussHGFun` — power-series representation and analyticity of
  `regularizedGaussHGFun` on the open unit disk.
* `Complex.deriv_regularizedGaussHGFun`, `Complex.hasDerivAt_regularizedGaussHGFun` — the derivative
  `a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z` on `‖z‖ < 1` (DLMF 15.5.1).
* `Complex.regularizedGaussHGFun_eq_sub_mul_add_mul`,
  `Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul`,
  `Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq`,
  `Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq_mul`,
  `Complex.mul_one_sub_mul_deriv_regularizedGaussHGFun` — parameter-shift and first-order
  contiguous-derivative identities on `‖z‖ < 1` (DLMF §15.5).
* `Complex.regularizedGaussHGFun_eq_mul_one_sub_mul_add_mul` — the three-term relation
  `𝐅(a, b; c; z) = c (1 - z) 𝐅(a + 1, b + 1; c + 1; z) + (c - a)(c - b) z 𝐅(a + 1, b + 1; c + 2; z)`
  on `‖z‖ < 1`.
* `Complex.choose_mul_coeff_regularizedGaussHGFunSeries` — the coefficient shift
  `C(m + i, m) 𝐅ₘ₊ᵢ = (a)ₘ (b)ₘ / m! · 𝐅(a + m, b + m; c + m)ᵢ`.
* `Complex.norm_regularizedGaussHGFun_le_tsum` — the majorant bound
  `‖𝐅(a, b; c; w)‖ ≤ ∑ ‖𝐅ⱼ‖ yʲ` for `‖w‖ ≤ y < 1`.
* `Complex.hasSum_choose_mul_coeff_regularizedGaussHGFunSeries`,
  `Complex.hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries` — the absolutely convergent
  binomial double series of `𝐅(a, b; c; u + z)` in powers of `u` and `z` for `‖u‖ + ‖z‖ < 1`.
* `Complex.coeff_regularizedGaussHGFunSeries_eq_sub_mul_add_mul` — the shift of DLMF 15.5.15 for
  the coefficients of the series, which holds for every `z`.
* `Complex.analyticAt_uncurry_regularizedGaussHGFun`, `AnalyticAt.regularizedGaussHGFun`,
  `DifferentiableAt.regularizedGaussHGFun`, `DifferentiableWithinAt.regularizedGaussHGFun`,
  `DifferentiableOn.regularizedGaussHGFun`, `Differentiable.regularizedGaussHGFun` — joint
  analyticity of `(a, b, c, z) ↦ regularizedGaussHGFun a b c z` on `‖z‖ < 1` and composition with
  analytic or holomorphic maps on complex normed spaces.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology ENNReal

namespace Complex

/-- The coefficients of `₀F₁(; b; z)` are `1 / (n! Γ(b + n))`. -/
@[simp]
theorem regularizedHGFunCoeff_zero_singleton (b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff 0 {b} n = (n ! * Gamma (b + n))⁻¹ := by
  simp [regularizedHGFunCoeff]

/-- At zero argument and a real parameter, the real part of `₀F₁(; b; 0)` is `1 / Γ(b)`,
including the poles of `Γ`, where its inverse vanishes. -/
theorem regularizedHGFun_zero_singleton_ofReal_zero_re (b : ℝ) :
    (regularizedHGFun 0 {(b : ℂ)} 0).re = (Real.Gamma b)⁻¹ := by
  have h : regularizedHGFun 0 {(b : ℂ)} 0 = (((Real.Gamma b)⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv, ← Gamma_ofReal]
    simp
  rw [h, ofReal_re]

/-- If `0` is an upper parameter, all positive-degree terms of the regularized hypergeometric
series vanish, so `regularizedHGFun a b z = (b.map Gamma).prod⁻¹`. -/
theorem regularizedHGFun_of_zero_mem {a b : Multiset ℂ} (h : (0 : ℂ) ∈ a) (z : ℂ) :
    regularizedHGFun a b z = (b.map Gamma).prod⁻¹ := by
  rw [regularizedHGFun, regularizedHGFunSeries, FormalMultilinearSeries.sum, tsum_eq_single 0]
  · simp [regularizedHGFunCoeff]
  · intro n hn
    simp [regularizedHGFunCoeff_eq_zero_left a b n 0 (by simpa using h) (Nat.pos_of_ne_zero hn)]

private theorem regularizedHGFunCoeff_pair_singleton (a b c : ℂ) (k : ℕ) :
    regularizedHGFunCoeff {a, b} {c} k = (regularizedGaussHGFunSeries a b c).coeff k := by
  rw [regularizedGaussHGFunSeries, regularizedHGFunSeries_coeff]

/-- Inside the convergence ball of `regularizedHGFunSeries a b`, the regularized hypergeometric
series converges to `regularizedHGFun a b z`. -/
theorem hasSum_regularizedHGFun_of_mem_eball {a b : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  simpa [regularizedHGFun, regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    mul_comm] using (regularizedHGFunSeries a b).hasSum hz

/-- Inside the convergence ball of `regularizedHGFunSeries a b`, the regularized hypergeometric
series converges absolutely. -/
theorem summable_norm_regularizedHGFun_of_mem_eball {a b : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ := by
  simpa [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
    (regularizedHGFunSeries a b).summable_norm_apply hz

/-- When there are at most as many upper as lower parameters, the regularized hypergeometric
series converges to `regularizedHGFun a b z` at every `z`. -/
theorem hasSum_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- When there is one more upper than lower parameter, the regularized hypergeometric series
converges to `regularizedHGFun a b z` on the open unit disk `‖z‖ < 1`. -/
theorem hasSum_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one h) <| by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- When there is one more upper than lower parameter, the regularized hypergeometric series
converges absolutely on the open unit disk `‖z‖ < 1`. -/
theorem summable_norm_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ :=
  summable_norm_regularizedHGFun_of_mem_eball <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one h) <| by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- On the open unit disk `‖z‖ < 1`, the regularized Gauss hypergeometric power series converges
to `regularizedGaussHGFun a b c z`. -/
theorem hasSum_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      (regularizedGaussHGFun a b c z) := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun]
  simpa only [regularizedHGFunSeries_coeff] using
    hasSum_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- On the open unit disk `‖z‖ < 1`, the regularized Gauss hypergeometric power series converges
absolutely. -/
theorem summable_norm_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b c).coeff n * z ^ n‖ := by
  rw [regularizedGaussHGFunSeries]
  simpa only [regularizedHGFunSeries_coeff] using
    summable_norm_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- When there are at most as many upper as lower parameters, the regularized hypergeometric
series converges absolutely at every `z`. -/
theorem summable_norm_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ :=
  summable_norm_regularizedHGFun_of_mem_eball (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- When there are at most as many upper as lower parameters, `regularizedHGFun a b` is entire. -/
@[fun_prop]
theorem differentiable_regularizedHGFun_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    Differentiable ℂ (regularizedHGFun a b) :=
  fun z => (analyticAt_regularizedHGFun_of_card_le h z).differentiableAt

/-- When there are at most as many upper as lower parameters, the derivative of
`regularizedHGFun a b` is the sum of its termwise differentiated power series. -/
theorem hasSum_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * regularizedHGFunCoeff a b (n + 1) * z ^ n)
      (deriv (regularizedHGFun a b) z) := by
  set R : ℝ := ‖z‖ + 1
  have hfun : regularizedHGFun a b = fun w => ∑' n, regularizedHGFunCoeff a b n * w ^ n :=
    funext fun w => (hasSum_regularizedHGFun h w).tsum_eq.symm
  have hd := hasSum_deriv_of_summable_norm (summable_norm_regularizedHGFun h (R : ℂ))
    (F := fun n w => regularizedHGFunCoeff a b n * w ^ n) (U := Metric.ball 0 R)
    (fun n => ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => ?_) (z := z) (by simp [R])
  · rw [hfun]
    convert (hasSum_nat_add_iff' 1).mpr hd using 1
    · ext n
      simp only [deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
      push_cast
      ring
    · simp
  · rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr

/-- The derivative of `₀F₁(; b; z)` in `z` is `₀F₁(; b + 1; z)`, for every complex `b`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := 0) (b := {b}) (z := z) (by simp)


end Complex
