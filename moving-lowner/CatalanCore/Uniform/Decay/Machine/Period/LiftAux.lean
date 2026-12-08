module

public import CatalanCore.Uniform.Decay.Machine.CurveCalculus
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 proof wave, group A: analytic support for the lift (T4, T4b, T5, T7)

Continuity of the evaluation, local injectivity from a simple root (T7), the local root branch from the
implicit function theorem, and the polynomial-in-`y` view `polyAt` (coefficients, evaluation, degree,
the Cauchy-type root bound).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)
open Filter Topology

section
variable {n : ℕ}

theorem continuous_cpolyAt_z (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) :
    Continuous fun z : ℂ => cpolyAt p x z :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_cpolyAt_z p x z).continuousAt

theorem CurvePoly.continuous_eval (P : CurvePoly n) (x : Fin n → ℝ) :
    Continuous fun q : ℂ × ℂ => P.eval x q.1 q.2 := by
  unfold CurvePoly.eval
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((continuous_cpolyAt_z _ x).comp continuous_fst).mul (continuous_snd.pow _)

/-- T7: a simple root gives local injectivity of the projection, uniformly in `z'`. -/
theorem CurvePoly.locallyInjective_aux (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ)
    (hy : (P.pder .y).eval x z y ≠ 0) :
    ∃ U ∈ nhds (z, y), ∀ z' y₁ y₂, (z', y₁) ∈ U → (z', y₂) ∈ U → P.eval x z' y₁ = 0 →
      P.eval x z' y₂ = 0 → y₁ = y₂ := by
  set a := (P.pder .y).eval x z y with ha
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr hy
  have hopen : IsOpen {q : ℂ × ℂ | ‖(P.pder .y).eval x q.1 q.2 - a‖ < ‖a‖ / 2} :=
    isOpen_lt (((P.pder .y).continuous_eval x).sub continuous_const).norm continuous_const
  have hmem : (z, y) ∈ {q : ℂ × ℂ | ‖(P.pder .y).eval x q.1 q.2 - a‖ < ‖a‖ / 2} := by
    show ‖(P.pder .y).eval x z y - a‖ < ‖a‖ / 2
    rw [← ha, sub_self, norm_zero]; exact half_pos hapos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  refine ⟨Metric.ball (z, y) ε, Metric.ball_mem_nhds _ hε, ?_⟩
  intro z' y₁ y₂ h1 h2 e1 e2
  have h1' : dist z' z < ε ∧ dist y₁ y < ε := by
    simpa [Prod.dist_eq, max_lt_iff] using Metric.mem_ball.mp h1
  have h2' : dist z' z < ε ∧ dist y₂ y < ε := by
    simpa [Prod.dist_eq, max_lt_iff] using Metric.mem_ball.mp h2
  have hs : ∀ w ∈ Metric.ball y ε, ‖(P.pder .y).eval x z' w - a‖ < ‖a‖ / 2 := by
    intro w hw
    have hq : (z', w) ∈ Metric.ball (z, y) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt h1'.1 (Metric.mem_ball.mp hw)
    have hq2 := hball hq
    simp only [Set.mem_setOf_eq] at hq2
    exact hq2
  have hd : ∀ w : ℂ, HasDerivAt (fun w => P.eval x z' w - a * w) ((P.pder .y).eval x z' w - a) w :=
    fun w => ((P.hasDerivAt_eval_y x z' w).sub ((hasDerivAt_id' w).const_mul a)).congr_deriv (by ring)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℂ => P.eval x z' w - a * w)
    (f' := fun w => (P.pder .y).eval x z' w - a) (s := Metric.ball y ε) (C := ‖a‖ / 2)
    (fun w _ => (hd w).hasDerivWithinAt) (fun w hw => (hs w hw).le) (convex_ball y ε)
    (Metric.mem_ball.mpr h1'.2) (Metric.mem_ball.mpr h2'.2)
  have h3 : ‖P.eval x z' y₂ - a * y₂ - (P.eval x z' y₁ - a * y₁)‖ ≤ ‖a‖ / 2 * ‖y₂ - y₁‖ := hmv
  have e : P.eval x z' y₂ - a * y₂ - (P.eval x z' y₁ - a * y₁) = -(a * (y₂ - y₁)) := by
    rw [e1, e2]; ring
  rw [e, norm_neg, norm_mul] at h3
  by_contra hne
  have tpos : 0 < ‖y₂ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have := mul_pos (half_pos hapos) tpos
  nlinarith

/-- The local root branch: a simple root continues to a function `ψ` near `z`, whose graph is the zero set
near `(z, y)` (implicit function theorem; only partial derivatives are needed). -/
theorem CurvePoly.exists_branch (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ)
    (h : P.eval x z y = 0) (hy : (P.pder .y).eval x z y ≠ 0) :
    ∃ ψ : ℂ → ℂ, Tendsto ψ (𝓝 z) (𝓝 y) ∧
      ∀ᶠ v in 𝓝 (z, y), (P.eval x v.1 v.2 = 0 ↔ ψ v.1 = v.2) := by
  let f : ℂ → ℂ → ℂ := fun z y => P.eval x z y
  let f₁ : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun z y => (1 : ℂ →L[ℂ] ℂ).smulRight ((P.pder .z).eval x z y)
  let f₂ : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun z y => (1 : ℂ →L[ℂ] ℂ).smulRight ((P.pder .y).eval x z y)
  have df₁ : ∀ᶠ v in 𝓝 (z, y), HasFDerivAt (f · v.2) (f₁ v.1 v.2) v.1 :=
    Filter.Eventually.of_forall fun v => (P.hasDerivAt_eval_z x v.1 v.2).hasFDerivAt
  have df₂ : ∀ᶠ v in 𝓝 (z, y), HasFDerivAt (f v.1 ·) (f₂ v.1 v.2) v.2 :=
    Filter.Eventually.of_forall fun v => (P.hasDerivAt_eval_y x v.1 v.2).hasFDerivAt
  have hsm : ∀ d : ℂ, (1 : ℂ →L[ℂ] ℂ).smulRight d = d • (1 : ℂ →L[ℂ] ℂ) := fun d => by
    ext w; simp [mul_comm]
  have cf₁ : ContinuousAt (Function.uncurry f₁) (z, y) := by
    have : Function.uncurry f₁ = fun q : ℂ × ℂ => ((P.pder .z).eval x q.1 q.2) • (1 : ℂ →L[ℂ] ℂ) := by
      funext q; simp only [Function.uncurry, f₁, hsm]
    rw [this]
    exact (((P.pder .z).continuous_eval x).smul continuous_const).continuousAt
  have cf₂ : ContinuousAt (Function.uncurry f₂) (z, y) := by
    have : Function.uncurry f₂ = fun q : ℂ × ℂ => ((P.pder .y).eval x q.1 q.2) • (1 : ℂ →L[ℂ] ℂ) := by
      funext q; simp only [Function.uncurry, f₂, hsm]
    rw [this]
    exact (((P.pder .y).continuous_eval x).smul continuous_const).continuousAt
  have hinv : (f₂ (z, y).1 (z, y).2).IsInvertible := by
    show ((1 : ℂ →L[ℂ] ℂ).smulRight ((P.pder .y).eval x z y)).IsInvertible
    rw [hsm]
    refine ⟨ContinuousLinearEquiv.equivOfInverse ((P.pder .y).eval x z y • (1 : ℂ →L[ℂ] ℂ))
      (((P.pder .y).eval x z y)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) ?_ ?_, ?_⟩
    · first | (ext w; simp [hy]) | (intro w; simp [hy])
    · first | (ext w; simp [hy]) | (intro w; simp [hy])
    · first | rfl | (ext w; simp)
  have key := eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hinv
  refine ⟨implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hinv,
    tendsto_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hinv, ?_⟩
  filter_upwards [key] with v hv
  simpa [f, h] using hv

/-! ### `polyAt` -/

theorem CurvePoly.polyAt_coeff (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (m : ℕ) :
    (P.polyAt x z).coeff m =
      if h : m < P.deg + 1 then cpolyAt (P.coeff ⟨m, h⟩) x z else 0 := by
  unfold CurvePoly.polyAt
  show (Polynomial.lcoeff ℂ m) (∑ k : Fin (P.deg + 1), Polynomial.C (cpolyAt (P.coeff k) x z) *
    Polynomial.X ^ (k : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m < P.deg + 1
  · rw [dif_pos h, Finset.sum_eq_single (⟨m, h⟩ : Fin (P.deg + 1))]
    · simp
    · intro b _ hb
      have : m ≠ b := fun e => hb (Fin.ext e.symm)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : m ≠ b := by have := b.isLt; omega
    simp [this]

theorem CurvePoly.eval_polyAt (P : CurvePoly n) (x : Fin n → ℝ) (z w : ℂ) :
    (P.polyAt x z).eval w = P.eval x z w := by
  unfold CurvePoly.polyAt CurvePoly.eval
  show (Polynomial.evalRingHom w) (∑ k : Fin (P.deg + 1), Polynomial.C (cpolyAt (P.coeff k) x z) *
    Polynomial.X ^ (k : ℕ)) = _
  rw [map_sum]
  simp

theorem CurvePoly.natDegree_polyAt (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ)
    (hl : cpolyAt P.lead x z ≠ 0) : (P.polyAt x z).natDegree = P.deg := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [P.polyAt_coeff, dif_neg (by omega)]
  · rw [P.polyAt_coeff, dif_pos (by omega)]
    exact hl

theorem CurvePoly.polyAt_ne_zero (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ)
    (hl : cpolyAt P.lead x z ≠ 0) : P.polyAt x z ≠ 0 := by
  intro h
  have := P.polyAt_coeff x z P.deg
  rw [h, Polynomial.coeff_zero, dif_pos (by omega)] at this
  exact hl this.symm

/-- A root of a separable `y`-polynomial is simple: the formal `y`-derivative is nonzero there. -/
theorem CurvePoly.pder_ne_zero_of_sheet (P : CurvePoly n) (x : Fin n → ℝ) {z y : ℂ}
    (hs : (P.polyAt x z).Separable) (h : P.eval x z y = 0) : (P.pder .y).eval x z y ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hs
  have h1 := congrArg (Polynomial.eval y) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h1
  rw [P.eval_polyAt, h, mul_zero, zero_add] at h1
  have hder : Polynomial.eval y (Polynomial.derivative (P.polyAt x z)) = (P.pder .y).eval x z y := by
    have h2 := Polynomial.hasDerivAt (P.polyAt x z) y
    have h3 := P.hasDerivAt_eval_y x z y
    have hfun : (fun w => Polynomial.eval w (P.polyAt x z)) = fun w => P.eval x z w :=
      funext fun w => P.eval_polyAt x z w
    rw [hfun] at h2
    exact h2.unique h3
  rw [hder] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-! ### The coefficient list and the Cauchy-type root bound -/

/-- The coefficient of `y^k` at `(x, z)`, `0` above the degree. -/
noncomputable def CurvePoly.cval (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  if h : k < P.deg + 1 then cpolyAt (P.coeff ⟨k, h⟩) x z else 0

theorem CurvePoly.continuous_cval (P : CurvePoly n) (x : Fin n → ℝ) (k : ℕ) :
    Continuous fun z : ℂ => P.cval x z k := by
  unfold CurvePoly.cval
  by_cases h : k < P.deg + 1
  · simp only [dif_pos h]; exact continuous_cpolyAt_z _ x
  · simp only [dif_neg h]; exact continuous_const

theorem CurvePoly.eval_eq_range (P : CurvePoly n) (x : Fin n → ℝ) (z w : ℂ) :
    P.eval x z w = ∑ k ∈ Finset.range (P.deg + 1), P.cval x z k * w ^ k := by
  unfold CurvePoly.eval
  rw [Finset.sum_range (fun k => P.cval x z k * w ^ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CurvePoly.cval, dif_pos k.isLt]

theorem CurvePoly.root_bound (P : CurvePoly n) (x : Fin n → ℝ) {z y : ℂ}
    (hl : cpolyAt P.lead x z ≠ 0) (h : P.eval x z y = 0) :
    ‖y‖ ≤ 1 + (∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖) / ‖cpolyAt P.lead x z‖ := by
  have hlead : P.cval x z P.deg = cpolyAt P.lead x z := by
    simp only [CurvePoly.cval, CurvePoly.lead, Nat.lt_succ_self, dite_true]
    try rfl
  have hlpos : 0 < ‖cpolyAt P.lead x z‖ := norm_pos_iff.mpr hl
  have hS : 0 ≤ ∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdiv : 0 ≤ (∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖) / ‖cpolyAt P.lead x z‖ :=
    div_nonneg hS hlpos.le
  by_cases hy1 : ‖y‖ ≤ 1
  · linarith
  rw [not_le] at hy1
  rw [P.eval_eq_range, Finset.sum_range_succ, hlead] at h
  rcases Nat.eq_zero_or_pos P.deg with hd | hd
  · rw [hd] at h
    exact absurd (by simpa using h) hl
  have h4 : ‖cpolyAt P.lead x z‖ * ‖y‖ ^ P.deg ≤
      (∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖) * ‖y‖ ^ (P.deg - 1) := by
    have e : cpolyAt P.lead x z * y ^ P.deg = -(∑ k ∈ Finset.range P.deg, P.cval x z k * y ^ k) := by
      linear_combination h
    have := congrArg norm e
    rw [norm_neg, norm_mul, norm_pow] at this
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hy1.le (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
  have hypos : 0 < ‖y‖ ^ (P.deg - 1) := pow_pos (by linarith) _
  have h5 : ‖cpolyAt P.lead x z‖ * ‖y‖ ≤ ∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖ := by
    have e2 : ‖y‖ ^ P.deg = ‖y‖ * ‖y‖ ^ (P.deg - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e2] at h4
    refine le_of_mul_le_mul_right ?_ hypos
    calc ‖cpolyAt P.lead x z‖ * ‖y‖ * ‖y‖ ^ (P.deg - 1)
        = ‖cpolyAt P.lead x z‖ * (‖y‖ * ‖y‖ ^ (P.deg - 1)) := by ring
      _ ≤ _ := h4
  have h6 : ‖y‖ ≤ (∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖) / ‖cpolyAt P.lead x z‖ := by
    rw [le_div_iff₀ hlpos]; linarith
  linarith

end

end CatalanCore.Uniform.Decay.Machine
