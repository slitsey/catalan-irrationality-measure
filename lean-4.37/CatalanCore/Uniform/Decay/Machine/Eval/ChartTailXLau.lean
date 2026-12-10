module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartLaurentB
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXDiff
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!# DF05 fp-x: the Laurent finite part on a fixed circle (Cauchy kernel)

Curve-free. For `f` continuous on `|ζ| ≤ R` and holomorphic inside, the Taylor coefficients and the order-`q`
Taylor remainder are circle integrals over the FIXED circle `|ζ| = R`:
`b_j = (2π)⁻¹ ∫ f(ζθ) ζθ^{-j} dθ`, and
`f(u) - ∑_{j<q} b_j u^j = (2π)⁻¹ ∫ ζθ f(ζθ) (u/ζθ)^q / (ζθ - u) dθ`  (`|u| < R`).
Hence the `K = q` Laurent remainder of `lauG` is `lauR q q b f τs ρ = (2π)⁻¹ ∫ τs ζθ (ζθ^q)⁻¹ f(ζθ)/(ζθ - ρ τs) dθ`,
a quantity whose parameter dependence is entirely in `f(·)(ζθ)` and `τs`. `finitePart_decomp` is the finite part of
`-∫_δ^1 (∑ a_m ρ^{-(m+1)} + A)` for a continuous bounded `A`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex
open Polynomial (X C)

/-- The Taylor coefficient of `f` read on the circle `|ζ| = R`. -/
noncomputable def circleCoeff (R : ℝ) (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi),
    f (circleMap 0 R θ) * (circleMap 0 R θ ^ j)⁻¹

theorem norm_circleMap_R {R : ℝ} (hR : 0 < R) (θ : ℝ) : ‖circleMap 0 R θ‖ = R := by
  rw [norm_circleMap_zero, abs_of_pos hR]

theorem circleMap_ne_zero {R : ℝ} (hR : 0 < R) (θ : ℝ) : circleMap 0 R θ ≠ 0 := by
  intro h
  have := norm_circleMap_R hR θ
  rw [h, norm_zero] at this
  linarith

theorem circleMap_sub_ne_zero {R : ℝ} {u : ℂ} (hu : ‖u‖ < R) (θ : ℝ) : circleMap 0 R θ - u ≠ 0 := by
  intro h
  have h1 : circleMap 0 R θ = u := sub_eq_zero.mp h
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hu
  have := norm_circleMap_R hR θ
  rw [h1] at this
  linarith

theorem circle_continuousOn {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 R)) :
    ContinuousOn (fun θ => f (circleMap 0 R θ)) (Set.Icc 0 (2 * Real.pi)) :=
  hf.comp (continuous_circleMap 0 R).continuousOn (fun θ _ => by
    rw [mem_closedBall_zero_iff, norm_circleMap_R hR])

/-- Cauchy's formula on the circle as an `Icc` integral. -/
theorem circle_cauchy {R : ℝ} {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall 0 R))
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) {u : ℂ} (hu : ‖u‖ < R) :
    f u = (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi),
      circleMap 0 R θ * ((circleMap 0 R θ - u)⁻¹ * f (circleMap 0 R θ)) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hu
  have hub : u ∈ Metric.ball (0 : ℂ) R := by simpa using hu
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) Set.countable_empty hub hc (fun z hz => (hd z hz.1).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz.1))
  rw [circleIntegral_def_Icc] at h
  simp only [deriv_circleMap, smul_eq_mul] at h
  rw [← h]
  have e : ∀ θ : ℝ, circleMap 0 R θ * Complex.I * ((circleMap 0 R θ - u)⁻¹ * f (circleMap 0 R θ)) =
      Complex.I * (circleMap 0 R θ * ((circleMap 0 R θ - u)⁻¹ * f (circleMap 0 R θ))) := fun θ => by ring
  simp only [e]
  rw [MeasureTheory.integral_const_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem integrableOn_circle {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc 0 (2 * Real.pi))) :
    IntegrableOn g (Set.Icc 0 (2 * Real.pi)) volume :=
  hg.integrableOn_compact isCompact_Icc

theorem alg_remainder (ζ f u : ℂ) (q : ℕ) (hz : ζ ≠ 0) (hs : ζ - u ≠ 0) :
    ζ * ((ζ - u)⁻¹ * f) - f * ∑ i ∈ range q, (u / ζ) ^ i = ζ * f * ((u / ζ) ^ q * (ζ - u)⁻¹) := by
  have hr : u / ζ ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hz] at h
    exact hs (by rw [h]; ring)
  rw [geom_sum_eq hr q]
  generalize (u / ζ) ^ q = P
  have hus : u - ζ ≠ 0 := fun h => hs (by linear_combination -h)
  rw [div_sub_one hz]
  field_simp
  ring

theorem alg_lauR (τ ζ f u : ℂ) (q : ℕ) (hz : ζ ≠ 0) (hs : ζ - u ≠ 0) (hq : u ^ q ≠ 0) :
    τ * (ζ * (ζ ^ q)⁻¹ * f * (ζ - u)⁻¹) = (τ * (u ^ q)⁻¹) * (ζ * f * ((u / ζ) ^ q * (ζ - u)⁻¹)) := by
  rw [div_pow]
  field_simp

/-- The order-`q` Taylor remainder as a circle integral. -/
theorem circle_remainder {R : ℝ} {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall 0 R))
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) {u : ℂ} (hu : ‖u‖ < R) (q : ℕ) :
    f u - ∑ j ∈ range q, circleCoeff R f j * u ^ j =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi),
        circleMap 0 R θ * f (circleMap 0 R θ) * ((u / circleMap 0 R θ) ^ q * (circleMap 0 R θ - u)⁻¹) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hu
  have hfc := circle_continuousOn hR hc
  have hcm : Continuous fun θ : ℝ => circleMap 0 R θ := continuous_circleMap 0 R
  have hne : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 := circleMap_ne_zero hR
  have hsn : ∀ θ : ℝ, circleMap 0 R θ - u ≠ 0 := circleMap_sub_ne_zero hu
  -- integrability of the pieces
  have hI1 : ContinuousOn (fun θ : ℝ => circleMap 0 R θ * ((circleMap 0 R θ - u)⁻¹ * f (circleMap 0 R θ)))
      (Set.Icc 0 (2 * Real.pi)) :=
    hcm.continuousOn.mul ((hcm.sub continuous_const).continuousOn.inv₀ (fun θ _ => hsn θ) |>.mul hfc)
  have hIj : ∀ j : ℕ, ContinuousOn (fun θ : ℝ => f (circleMap 0 R θ) * (circleMap 0 R θ ^ j)⁻¹)
      (Set.Icc 0 (2 * Real.pi)) := fun j =>
    hfc.mul ((hcm.pow j).continuousOn.inv₀ (fun θ _ => pow_ne_zero _ (hne θ)))
  have hsum : (∑ j ∈ range q, circleCoeff R f j * u ^ j) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi),
        ∑ j ∈ range q, f (circleMap 0 R θ) * (u / circleMap 0 R θ) ^ j := by
    have e : ∀ θ : ℝ, ∑ j ∈ range q, f (circleMap 0 R θ) * (u / circleMap 0 R θ) ^ j =
        ∑ j ∈ range q, (f (circleMap 0 R θ) * (circleMap 0 R θ ^ j)⁻¹) * u ^ j := by
      intro θ
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, div_eq_mul_inv]; ring
    simp only [e]
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => (integrableOn_circle hR (hIj j)).mul_const _)]
    simp only [circleCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_mul_const]; ring
  rw [hsum, circle_cauchy hc hd hu, ← mul_sub, ← integral_sub (integrableOn_circle hR hI1)]
  swap
  · refine integrableOn_circle hR ?_
    exact continuousOn_finsetSum _ fun j _ => hfc.mul
      ((continuous_const.div hcm (fun θ => hne θ)).pow j).continuousOn
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
  have hz := hne θ
  have hs := hsn θ
  rw [← Finset.mul_sum]
  exact alg_remainder _ _ _ q hz hs

/-- The `K = q` Laurent remainder as a circle integral. -/
theorem lauR_circle {R : ℝ} {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall 0 R))
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) {τs : ℂ} (hτ : τs ≠ 0) (hτR : ‖τs‖ ≤ R / 2) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (q : ℕ) :
    lauR q q (circleCoeff R f) f τs ρ = (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi),
      τs * (circleMap 0 R θ * (circleMap 0 R θ ^ q)⁻¹ * f (circleMap 0 R θ) *
        (circleMap 0 R θ - (ρ : ℂ) * τs)⁻¹) := by
  have hR : 0 < R := by
    have : 0 ≤ ‖τs‖ := norm_nonneg _
    have : 0 < ‖τs‖ := norm_pos_iff.mpr hτ
    linarith
  have hu : ‖(ρ : ℂ) * τs‖ < R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have : ρ * ‖τs‖ ≤ 1 * ‖τs‖ := mul_le_mul_of_nonneg_right hρ1 (norm_nonneg _)
    have : 0 < ‖τs‖ := norm_pos_iff.mpr hτ
    linarith
  have h0 : (ρ : ℂ) * τs ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') hτ
  have hrem := circle_remainder hc hd hu q
  have key : (∫ θ in Set.Icc 0 (2 * Real.pi),
      τs * (circleMap 0 R θ * (circleMap 0 R θ ^ q)⁻¹ * f (circleMap 0 R θ) *
        (circleMap 0 R θ - (ρ : ℂ) * τs)⁻¹)) =
      (τs * (((ρ : ℂ) * τs) ^ q)⁻¹) * ∫ θ in Set.Icc 0 (2 * Real.pi),
        circleMap 0 R θ * f (circleMap 0 R θ) *
          ((((ρ : ℂ) * τs) / circleMap 0 R θ) ^ q * (circleMap 0 R θ - (ρ : ℂ) * τs)⁻¹) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    have hz := circleMap_ne_zero hR θ
    have hs := circleMap_sub_ne_zero hu θ
    have hq : ((ρ : ℂ) * τs) ^ q ≠ 0 := pow_ne_zero _ h0
    exact alg_lauR _ _ _ _ q hz hs hq
  unfold lauR lauRem
  rw [hrem, key]
  ring

/-! ## The finite part of a Laurent integrand with a continuous bounded regular part -/

theorem finitePart_decomp {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {q : ℕ} (a : ℕ → ℂ) {A : ℝ → ℂ}
    (hAc : ContinuousOn A (Set.Ioc 0 1)) (hAi : IntervalIntegrable A volume 0 1) {I : ℝ → ℂ}
    (hI : ∀ ε : ℝ, 0 < ε → ε < c → I ε = -∫ ρ in (((ε / c) ^ ((e : ℝ)⁻¹)))..1,
      ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ)) :
    ∃ (P : Polynomial ℂ) (r : ℂ), HasFinitePartE e I P r
      (lauConst q a - (lauLogCoeff q a / e) * (Real.log c : ℂ) - ∫ ρ in (0 : ℝ)..1, A ρ) := by
  set Φ : ℝ → ℂ := fun δ => ∫ ρ in δ..1, ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ)
    with hΦdef
  have hΦ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ) = -lauConst q a + ∫ ρ in δ..1, A ρ := by
    intro δ hδ hδ1
    simp only [hΦdef]
    rw [lau_identity a hAc hδ hδ1, lauPoly_eval]
    ring
  have hlim : Tendsto (fun δ : ℝ => Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a)) := by
    have h1 := (lau_tendsto hAi).const_add (-lauConst q a)
    rw [show (-lauConst q a + ∫ ρ in (0 : ℝ)..1, A ρ) = (∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a by ring]
      at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    exact (hΦ δ hδ.1 hδ.2.le).symm
  have hfp := hasFinitePartE_of_delta he hc (I := I) (Φ := Φ) (lauPoly q a) (lauPoly_coeff_zero q a)
    (-lauLogCoeff q a) _ (fun ε hε0 hεc => hI ε hε0 hεc) hlim
  have hv : lauConst q a - (lauLogCoeff q a / e) * (Real.log c : ℂ) - ∫ ρ in (0 : ℝ)..1, A ρ =
      -((∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a) + ((-lauLogCoeff q a) / e) * (Real.log c : ℂ) := by
    ring
  rw [hv]
  exact ⟨_, _, hfp⟩

/-! ## Derivatives of the finite-part constants in a parameter -/

theorem hasFDerivWithinAt_lauConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {x : E} (q : ℕ) {a : E → ℕ → ℂ} {a' : ℕ → E →L[ℝ] ℂ}
    (ha : ∀ m, HasFDerivWithinAt (fun y => a y m) (a' m) C x) :
    HasFDerivWithinAt (fun y => lauConst q (a y)) (∑ m ∈ Ico 1 q, ((m : ℂ))⁻¹ • a' m) C x := by
  have h := HasFDerivWithinAt.sum (u := Ico 1 q) (fun m _ => (ha m).const_smul ((m : ℂ)⁻¹))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) ?_
  · simp [lauConst, div_eq_inv_mul, Finset.sum_apply]
  · simp [lauConst, div_eq_inv_mul, Finset.sum_apply]

theorem hasFDerivWithinAt_lauLogCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {x : E} (q : ℕ) {a : E → ℕ → ℂ} {a' : ℕ → E →L[ℝ] ℂ}
    (ha : ∀ m, HasFDerivWithinAt (fun y => a y m) (a' m) C x) :
    HasFDerivWithinAt (fun y => lauLogCoeff q (a y)) (if 0 < q then a' 0 else 0) C x := by
  unfold lauLogCoeff
  by_cases hq : 0 < q
  · simp only [hq, ite_true]; exact ha 0
  · simp only [hq, ite_false]; exact hasFDerivWithinAt_const _ _ _

/-- The derivative of the finite-part constant `lauConst - (lauLogCoeff / e) log c - ∫_0^1 A` in a parameter. -/
theorem hasFDerivWithinAt_finitePartConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hCc : IsCompact C) (hCv : Convex ℝ C) {x : E} (hx : x ∈ C) (q e : ℕ) (c : ℝ)
    {a : E → ℕ → ℂ} {a' : E → ℕ → E →L[ℝ] ℂ}
    (ha : ∀ y ∈ C, ∀ m, HasFDerivWithinAt (fun z => a z m) (a' y m) C y)
    {A : E → ℝ → ℂ} {A' : E → ℝ → E →L[ℝ] ℂ}
    (hA : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ C, HasFDerivWithinAt (fun z => A z ρ) (A' y ρ) C y)
    (hAc : ∀ y ∈ C, ContinuousOn (A y) (Set.Icc 0 1))
    (hA'c : ContinuousOn (fun p : E × ℝ => A' p.1 p.2) (C ×ˢ Set.Icc 0 1)) :
    HasFDerivWithinAt (fun y => lauConst q (a y) - (lauLogCoeff q (a y) / e) * (Real.log c : ℂ) -
        ∫ ρ in (0 : ℝ)..1, A y ρ)
      ((∑ m ∈ Ico 1 q, ((m : ℂ))⁻¹ • a' x m) -
        ((1 / (e : ℂ)) * (Real.log c : ℂ)) • (if 0 < q then a' x 0 else 0) -
        ∫ ρ in (0 : ℝ)..1, A' x ρ) C x := by
  have h1 := hasFDerivWithinAt_lauConst (C := C) (x := x) q (a := a) (a' := a' x) (ha x hx)
  have h2 := (hasFDerivWithinAt_lauLogCoeff (C := C) (x := x) q (a := a) (a' := a' x) (ha x hx)).const_smul
    ((1 / (e : ℂ)) * (Real.log c : ℂ))
  have h3 := hasFDerivWithinAt_integral (volume : Measure ℝ) isCompact_Icc hCc hCv (f := A) (f' := A')
    hA hAc hA'c hx
  have e0 : ∀ y : E, ∫ ρ in (0 : ℝ)..1, A y ρ = ∫ ρ in Set.Icc (0 : ℝ) 1, A y ρ := by
    intro y
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have e1 : ∫ ρ in (0 : ℝ)..1, A' x ρ = ∫ ρ in Set.Icc (0 : ℝ) 1, A' x ρ := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [e1]
  refine ((h1.sub h2).sub h3).congr (fun y _ => ?_) ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0 y]; ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0 x]; ring

end CatalanCore.Uniform.Decay.Machine.Eval
