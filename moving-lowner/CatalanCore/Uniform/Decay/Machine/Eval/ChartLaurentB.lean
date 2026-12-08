module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartLaurent
public import CatalanCore.Uniform.Decay.Machine.Hadamard

@[expose] public section

/-!# DF05 pw-assemble: the finite part of a chart tail integral (abstract, over `ℂ`)

For `ĝ(ρ) = τs (ρ τs)^{-q} body(ρ τs)` with `body` having Taylor coefficients `b_j` and a remainder
`≤ rem (ρ‖τs‖)^K` on the ray: `-∫_{δ_ε}^1 ĝ` has the Hadamard finite part (any ramification `e`),
equal to an explicit sum of the `b_j` plus an error of norm `≤ rem ‖τs‖^{K+1-q}/(K-q+1)`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset
open Polynomial (X C)

noncomputable def lauG (q : ℕ) (body : ℂ → ℂ) (τs : ℂ) (ρ : ℝ) : ℂ :=
  τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * body ((ρ : ℂ) * τs)

noncomputable def lauCoefA (q : ℕ) (b : ℕ → ℂ) (τs : ℂ) (m : ℕ) : ℂ := b (q - 1 - m) * (τs ^ m)⁻¹

noncomputable def lauBeta (q : ℕ) (b : ℕ → ℂ) (τs : ℂ) (j : ℕ) : ℂ := b j * τs ^ (j + 1 - q)

noncomputable def lauRem (K : ℕ) (b : ℕ → ℂ) (body : ℂ → ℂ) (τs : ℂ) (ρ : ℝ) : ℂ :=
  body ((ρ : ℂ) * τs) - ∑ j ∈ range K, b j * ((ρ : ℂ) * τs) ^ j

noncomputable def lauR (q K : ℕ) (b : ℕ → ℂ) (body : ℂ → ℂ) (τs : ℂ) (ρ : ℝ) : ℂ :=
  τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * lauRem K b body τs ρ

noncomputable def lauA (q K : ℕ) (b : ℕ → ℂ) (body : ℂ → ℂ) (τs : ℂ) (ρ : ℝ) : ℂ :=
  (∑ j ∈ Ico q K, lauBeta q b τs j * (ρ : ℂ) ^ (j - q)) + lauR q K b body τs ρ

theorem lau_split {q K : ℕ} (hq : q ≤ K) (b : ℕ → ℂ) (body : ℂ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    lauG q body τs ρ = (∑ m ∈ range q, lauCoefA q b τs m * (((ρ : ℂ)) ^ (m + 1))⁻¹) +
      lauA q K b body τs ρ := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hX0 : (ρ : ℂ) * τs ≠ 0 := mul_ne_zero hρc hτ
  have hbody : body ((ρ : ℂ) * τs) = lauRem K b body τs ρ + ∑ j ∈ range K, b j * ((ρ : ℂ) * τs) ^ j := by
    unfold lauRem; ring
  have hA : ∑ j ∈ range q, τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * (b j * ((ρ : ℂ) * τs) ^ j) =
      ∑ m ∈ range q, lauCoefA q b τs m * (((ρ : ℂ)) ^ (m + 1))⁻¹ := by
    rw [← Finset.sum_range_reflect (fun m => lauCoefA q b τs m * (((ρ : ℂ)) ^ (m + 1))⁻¹) q]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjq : j < q := Finset.mem_range.mp hj
    have hmj : q - 1 - (q - 1 - j) = j := by omega
    simp only [lauCoefA, hmj]
    obtain ⟨m, hm⟩ : ∃ m, q = j + m + 1 := ⟨q - 1 - j, by omega⟩
    have hm' : q - 1 - j = m := by omega
    rw [hm', hm]
    field_simp
    ring
  have hB : ∑ j ∈ Ico q K, τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * (b j * ((ρ : ℂ) * τs) ^ j) =
      ∑ j ∈ Ico q K, lauBeta q b τs j * (ρ : ℂ) ^ (j - q) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hqj : q ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨d, hd⟩ : ∃ d, j = q + d := ⟨j - q, by omega⟩
    subst hd
    simp only [lauBeta, Nat.add_sub_cancel_left, show q + d + 1 - q = d + 1 by omega]
    field_simp
    ring
  have e1 : τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * (lauRem K b body τs ρ + ∑ j ∈ range K, b j * ((ρ : ℂ) * τs) ^ j) =
      lauR q K b body τs ρ + (∑ j ∈ range q, τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * (b j * ((ρ : ℂ) * τs) ^ j)) +
        ∑ j ∈ Ico q K, τs * (((ρ : ℂ) * τs) ^ q)⁻¹ * (b j * ((ρ : ℂ) * τs) ^ j) := by
    rw [← Finset.sum_range_add_sum_Ico (fun j => b j * ((ρ : ℂ) * τs) ^ j) hq, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    unfold lauR
    ring
  unfold lauG lauA
  rw [hbody, e1, hA, hB]
  ring

theorem lauR_bound {q K : ℕ} (hq : q ≤ K) (b : ℕ → ℂ) (body : ℂ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {rem : ℝ}
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K b body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖lauR q K b body τs ρ‖ ≤ rem * ‖τs‖ ^ (K + 1 - q) * ρ ^ (K - q) := by
  obtain ⟨d, hd⟩ : ∃ d, K = q + d := ⟨K - q, by omega⟩
  subst hd
  have hτn : 0 < ‖τs‖ := norm_pos_iff.mpr hτ
  have h1 := hrem ρ hρ hρ1
  unfold lauR
  rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hpos : 0 < (ρ * ‖τs‖) ^ q := by positivity
  calc ‖τs‖ * ((ρ * ‖τs‖) ^ q)⁻¹ * ‖lauRem (q + d) b body τs ρ‖
      ≤ ‖τs‖ * ((ρ * ‖τs‖) ^ q)⁻¹ * (rem * (ρ * ‖τs‖) ^ (q + d)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = rem * ‖τs‖ ^ (q + d + 1 - q) * ρ ^ (q + d - q) := by
        rw [show q + d + 1 - q = d + 1 by omega, show q + d - q = d by omega, pow_add (ρ * ‖τs‖) q d]
        field_simp
        ring


noncomputable def lauPoly (q : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.Ico 1 q, C (a m / m) * X ^ m

theorem lauPoly_eval (q : ℕ) (a : ℕ → ℂ) (δ : ℝ) :
    (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) = lauPrincipal q a δ := by
  unfold lauPoly lauPrincipal
  simp [Polynomial.eval_finsetSum]

theorem lauPoly_coeff_zero (q : ℕ) (a : ℕ → ℂ) : (lauPoly q a).coeff 0 = 0 := by
  unfold lauPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  have : (0 : ℕ) ≠ m := by have := (Finset.mem_Ico.mp hm).1; omega
  simp [this]

theorem lauR_continuousOn {q K : ℕ} (b : ℕ → ℂ) {body : ℂ → ℂ} {τs : ℂ} (hτ : τs ≠ 0)
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1)) :
    ContinuousOn (lauR q K b body τs) (Set.Ioc 0 1) := by
  have hinv : ContinuousOn (fun ρ : ℝ => (((ρ : ℂ) * τs) ^ q)⁻¹) (Set.Ioc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) (fun ρ hρ => ?_)
    exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hρ.1.ne') hτ)
  have hrem : ContinuousOn (lauRem K b body τs) (Set.Ioc 0 1) := by
    unfold lauRem
    exact (hcont.mono Set.Ioc_subset_Icc_self).sub (continuousOn_finsetSum _ fun j _ => by fun_prop)
  unfold lauR
  exact (continuousOn_const.mul hinv).mul hrem

theorem lauR_integrable {q K : ℕ} (hq : q ≤ K) (b : ℕ → ℂ) {body : ℂ → ℂ} {τs : ℂ} (hτ : τs ≠ 0) {rem : ℝ}
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1))
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K b body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K) :
    IntervalIntegrable (lauR q K b body τs) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine MeasureTheory.Integrable.mono' (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (g := fun _ => |rem| * ‖τs‖ ^ (K + 1 - q)) (integrableOn_const (by simp))
    ((lauR_continuousOn b hτ hcont).aestronglyMeasurable measurableSet_Ioc) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun ρ hρ => ?_
  have h1 := lauR_bound hq b body hτ hrem hρ.1 hρ.2
  refine h1.trans ?_
  have hp : ρ ^ (K - q) ≤ 1 := pow_le_one₀ hρ.1.le hρ.2
  calc rem * ‖τs‖ ^ (K + 1 - q) * ρ ^ (K - q) ≤ |rem| * ‖τs‖ ^ (K + 1 - q) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hp
          (by have := hρ.1; positivity) (by positivity)
    _ = _ := mul_one _

theorem lauR_integral_bound {q K : ℕ} (hq : q ≤ K) (b : ℕ → ℂ) {body : ℂ → ℂ} {τs : ℂ} (hτ : τs ≠ 0)
    {rem : ℝ} (hrem0 : 0 ≤ rem)
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K b body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K) :
    ‖∫ ρ in (0 : ℝ)..1, lauR q K b body τs ρ‖ ≤ rem * ‖τs‖ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) (μ := volume)
    (f := lauR q K b body τs) (g := fun ρ : ℝ => rem * ‖τs‖ ^ (K + 1 - q) * ρ ^ (K - q)) zero_le_one
    (Filter.Eventually.of_forall fun ρ hρ => lauR_bound hq b body hτ hrem hρ.1 hρ.2)
    (by exact (Continuous.intervalIntegrable (by fun_prop) _ _))
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp
  ring

theorem lauA_integral {q K : ℕ} (hq : q ≤ K) (b : ℕ → ℂ) {body : ℂ → ℂ} {τs : ℂ} (hτ : τs ≠ 0) {rem : ℝ}
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1))
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K b body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K) :
    IntervalIntegrable (lauA q K b body τs) volume 0 1 ∧
    ∫ ρ in (0 : ℝ)..1, lauA q K b body τs ρ =
      (∑ j ∈ Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)) +
        ∫ ρ in (0 : ℝ)..1, lauR q K b body τs ρ := by
  have hpoly : ∀ j ∈ Ico q K, IntervalIntegrable (fun ρ : ℝ => lauBeta q b τs j * (ρ : ℂ) ^ (j - q))
      volume 0 1 := fun j _ => (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsum : IntervalIntegrable (fun ρ : ℝ => ∑ j ∈ Ico q K, lauBeta q b τs j * (ρ : ℂ) ^ (j - q))
      volume 0 1 := by
    have := IntervalIntegrable.sum (Ico q K) (μ := volume) (a := 0) (b := 1)
      (f := fun j ρ => lauBeta q b τs j * (ρ : ℂ) ^ (j - q)) hpoly
    rwa [Finset.sum_fn] at this
  have hR := lauR_integrable hq b hτ hcont hrem
  refine ⟨hsum.add hR, ?_⟩
  unfold lauA
  rw [intervalIntegral.integral_add hsum hR, integral_finset_sum' (Ico q K)
    (fun j ρ => lauBeta q b τs j * (ρ : ℂ) ^ (j - q)) hpoly]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hqj : q ≤ j := (Finset.mem_Ico.mp hj).1
  rw [intervalIntegral.integral_const_mul]
  have : ∫ ρ in (0 : ℝ)..1, (ρ : ℂ) ^ (j - q) = 1 / ((j + 1 - q : ℕ) : ℂ) := by
    have h1 : ∫ ρ in (0 : ℝ)..1, (ρ : ℂ) ^ (j - q) = ((∫ ρ in (0 : ℝ)..1, ρ ^ (j - q) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; push_cast; rfl
    rw [h1, integral_pow]
    have h2 : ((j + 1 - q : ℕ) : ℂ) = ((j - q : ℕ) : ℂ) + 1 := by
      rw [show j + 1 - q = (j - q) + 1 by omega]; push_cast; ring
    rw [h2]
    push_cast
    simp
  rw [this]
  ring


theorem hasFinitePartE_of_delta {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {I Φ : ℝ → ℂ}
    (P0 : Polynomial ℂ) (hP0 : P0.coeff 0 = 0) (B C0 : ℂ)
    (hI : ∀ ε : ℝ, 0 < ε → ε < c → I ε = -Φ ((ε / c) ^ ((e : ℝ)⁻¹)))
    (hΦ : Tendsto (fun δ : ℝ => Φ δ - P0.eval ((δ⁻¹ : ℝ) : ℂ) - B * (Real.log δ : ℂ)) (𝓝[>] 0) (𝓝 C0)) :
    HasFinitePartE e I (-(P0.comp (C ((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ) * X))) (-B / e)
      (-C0 + (B / e) * (Real.log c : ℂ)) := by
  have he' : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero]
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP0, neg_zero]
  · have hδ : Tendsto (fun ε : ℝ => (ε / c) ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hca : ContinuousAt (fun ε : ℝ => (ε / c) ^ ((e : ℝ)⁻¹)) 0 :=
          ContinuousAt.rpow_const (continuousAt_id.div_const c) (Or.inr he'.le)
        have h0 := hca.tendsto
        simp only [zero_div] at h0
        rw [Real.zero_rpow he'.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Real.rpow_pos_of_pos (div_pos hε hc) _
    have h1 := ((hΦ.comp hδ).neg).add_const ((B / e) * (Real.log c : ℂ))
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
    have hε0 : 0 < ε := hε.1
    simp only [Function.comp]
    have hδpos : 0 < (ε / c) ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos (div_pos hε0 hc) _
    have hsY : (c ^ ((e : ℝ)⁻¹)) * ((ε ^ ((e : ℝ)⁻¹))⁻¹) = (((ε / c) ^ ((e : ℝ)⁻¹)))⁻¹ := by
      rw [Real.div_rpow hε0.le hc.le, inv_div]
      have : ε ^ ((e : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
      field_simp
    have hlog : Real.log ((ε / c) ^ ((e : ℝ)⁻¹)) = (e : ℝ)⁻¹ * (Real.log ε - Real.log c) := by
      rw [Real.log_rpow (div_pos hε0 hc), Real.log_div hε0.ne' hc.ne']
    rw [hI ε hε0 hε.2]
    simp only [Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hc1 : (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) * (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) =
        (((((ε / c) ^ ((e : ℝ)⁻¹))⁻¹ : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul, hsY]
    rw [hc1, ← Complex.ofReal_log hε0.le, hlog]
    push_cast
    have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp
    ring

/-- The finite part of the Laurent tail integral, with the explicit formula and the remainder bound. -/
theorem laurent_finite_part {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {q K : ℕ} (hqK : q ≤ K)
    (b : ℕ → ℂ) {τs : ℂ} (hτ : τs ≠ 0) {rem : ℝ} (hrem0 : 0 ≤ rem) {body : ℂ → ℂ}
    (hcont : ContinuousOn (fun ρ : ℝ => body ((ρ : ℂ) * τs)) (Set.Icc 0 1))
    (hrem : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖lauRem K b body τs ρ‖ ≤ rem * (ρ * ‖τs‖) ^ K)
    {I : ℝ → ℂ}
    (hI : ∀ ε : ℝ, 0 < ε → ε < c →
      I ε = -∫ ρ in (((ε / c) ^ ((e : ℝ)⁻¹)))..1, lauG q body τs ρ) :
    ∃ (P : Polynomial ℂ) (r L E : ℂ), HasFinitePartE e I P r L ∧
      L = (lauConst q (lauCoefA q b τs) - ∑ j ∈ Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)
          - (lauLogCoeff q (lauCoefA q b τs) / e) * (Real.log c : ℂ)) + E ∧
      ‖E‖ ≤ rem * ‖τs‖ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) := by
  obtain ⟨hAi, hAint⟩ := lauA_integral hqK b hτ hcont hrem
  set a := lauCoefA q b τs with ha
  set A := lauA q K b body τs with hA
  have hAc : ContinuousOn A (Set.Ioc 0 1) := by
    have h1 : ContinuousOn (lauR q K b body τs) (Set.Ioc 0 1) := lauR_continuousOn b hτ hcont
    rw [hA]; unfold lauA
    exact (by fun_prop : Continuous fun ρ : ℝ => ∑ j ∈ Ico q K, lauBeta q b τs j * (ρ : ℂ) ^ (j - q)).continuousOn.add h1
  set Φ : ℝ → ℂ := fun δ => ∫ ρ in δ..1, lauG q body τs ρ with hΦdef
  have hΦ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ) = -lauConst q a + ∫ ρ in δ..1, A ρ := by
    intro δ hδ hδ1
    have hcongr : ∫ ρ in δ..1, lauG q body τs ρ =
        ∫ ρ in δ..1, ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ) := by
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le hδ1] at hρ
      exact lau_split hqK b body hτ (lt_of_lt_of_le hδ hρ.1)
    simp only [hΦdef]
    rw [hcongr, lau_identity a hAc hδ hδ1, lauPoly_eval]
    ring
  have hlim : Tendsto (fun δ : ℝ => Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a)) := by
    have h1 := (lau_tendsto hAi).const_add (-lauConst q a)
    rw [show (-lauConst q a + ∫ ρ in (0 : ℝ)..1, A ρ) = (∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a by ring] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    exact (hΦ δ hδ.1 hδ.2.le).symm
  have hfp := hasFinitePartE_of_delta he hc (I := I) (Φ := Φ) (lauPoly q a) (lauPoly_coeff_zero q a)
    (-lauLogCoeff q a) _ (fun ε hε0 hεc => hI ε hε0 hεc) hlim
  refine ⟨_, _, _, -∫ ρ in (0 : ℝ)..1, lauR q K b body τs ρ, hfp, ?_, ?_⟩
  · rw [hAint]
    ring
  · rw [norm_neg]
    exact lauR_integral_bound hqK b hτ hrem0 hrem

end CatalanCore.Uniform.Decay.Machine.Eval
