module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRows
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXExp

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative: the cumulative integral of a Laurent family has an expansion at the end

For a `CircleFam` `F`, `x ∈ F.C` and `q`, the cumulative integral `Γ(δ) = ∫_δ^1 lauG q (F.body x) (F.τs x)` has the
expansion `∑_{m=1}^{q-1} (a_m / m) δ^{-m} - a_0 log δ + K - ∑_{k<N} γ_k δ^{k+1}/(k+1) + O(δ^{N+1})`, `a_m = lcoef q x m`,
`γ_k = coeff x (q + k) · τs^{k+1}` (the Taylor coefficients of the regular part), `K = -lauConst + ∫_0^1 cA`. -/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex

/-- Cauchy's bound for the Taylor remainder from the circle. -/
theorem circle_remainder_bound {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall 0 R))
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ τ : ℂ, ‖τ‖ = R → ‖f τ‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ R / 2) (K : ℕ) :
    ‖f u - ∑ j ∈ range K, circleCoeff R f j * u ^ j‖ ≤ 2 * M * (‖u‖ / R) ^ K := by
  have hu' : ‖u‖ < R := by linarith
  rw [circle_remainder hc hd hu' K, norm_mul, norm_inv]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
  rw [hn]
  have hB : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖circleMap 0 R θ * f (circleMap 0 R θ) * ((u / circleMap 0 R θ) ^ K * (circleMap 0 R θ - u)⁻¹)‖ ≤
        2 * M * (‖u‖ / R) ^ K := by
    intro θ _
    have h1 : ‖circleMap 0 R θ‖ = R := norm_circleMap_R hR θ
    have h2 : R / 2 ≤ ‖circleMap 0 R θ - u‖ := by
      have := norm_sub_norm_le (circleMap 0 R θ) u
      rw [h1] at this
      linarith
    have h3 : ‖f (circleMap 0 R θ)‖ ≤ M := hM _ h1
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_div, norm_inv, h1]
    have h4 : (‖u‖ / R) ^ K ≥ 0 := by positivity
    have h5 : ‖circleMap 0 R θ - u‖⁻¹ ≤ 2 / R := by
      rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]; exact h2
    calc R * ‖f (circleMap 0 R θ)‖ * ((‖u‖ / R) ^ K * ‖circleMap 0 R θ - u‖⁻¹)
        ≤ R * M * ((‖u‖ / R) ^ K * (2 / R)) := by
          gcongr
      _ = 2 * M * (‖u‖ / R) ^ K := by field_simp
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun θ => circleMap 0 R θ * f (circleMap 0 R θ) *
      ((u / circleMap 0 R θ) ^ K * (circleMap 0 R θ - u)⁻¹)) (C := 2 * M * (‖u‖ / R) ^ K)
    (fun θ hθ => hB θ (by rw [Set.uIoc_of_le hpi.le] at hθ; exact ⟨hθ.1.le, hθ.2⟩))
  rw [intervalIntegral.integral_of_le hpi.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hI
  rw [sub_zero, abs_of_pos hpi] at hI
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in Set.Icc 0 (2 * Real.pi),
        circleMap 0 R θ * f (circleMap 0 R θ) * ((u / circleMap 0 R θ) ^ K * (circleMap 0 R θ - u)⁻¹)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * M * (‖u‖ / R) ^ K * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 2 * M * (‖u‖ / R) ^ K := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor expansion of the regular part `cA` with the Cauchy remainder. -/
theorem cA_taylor_bound (F : CircleFam E) (q N : ℕ) {x : E} (hx : x ∈ F.C) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ τ : ℂ, ‖τ‖ = F.R → ‖F.body x τ‖ ≤ M) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖F.cA q x ρ - ∑ k ∈ range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k‖ ≤
      (2 * M * ‖F.τs x‖ ^ (N + 1) / F.R ^ (q + N)) * ρ ^ N := by
  set τ := F.τs x with hτdef
  have hτ0 : τ ≠ 0 := F.hτ0 x hx
  have hτR : ‖τ‖ ≤ F.R / 2 := F.hτR x hx
  have hR := F.hR
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hζ0 : (ρ : ℂ) * τ ≠ 0 := mul_ne_zero hρc hτ0
  have hζn : ‖(ρ : ℂ) * τ‖ = ρ * ‖τ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hζR : ‖(ρ : ℂ) * τ‖ ≤ F.R / 2 := by
    rw [hζn]
    nlinarith [norm_nonneg τ]
  have hcA : F.cA q x ρ = lauR q q (F.coeff x) (F.body x) τ ρ :=
    (lauR_circle (F.hbodyC x hx) (F.hbodyD x hx) hτ0 hτR hρ hρ1 q).symm
  have hdiff : F.cA q x ρ - ∑ k ∈ range N, F.coeff x (q + k) * τ ^ (k + 1) * (ρ : ℂ) ^ k =
      lauR q (q + N) (F.coeff x) (F.body x) τ ρ := by
    rw [hcA]
    unfold lauR lauRem
    rw [Finset.sum_range_add (fun j => F.coeff x j * ((ρ : ℂ) * τ) ^ j) q N]
    have : ∑ k ∈ range N, F.coeff x (q + k) * τ ^ (k + 1) * (ρ : ℂ) ^ k =
        τ * (((ρ : ℂ) * τ) ^ q)⁻¹ * ∑ k ∈ range N, F.coeff x (q + k) * ((ρ : ℂ) * τ) ^ (q + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hq : ((ρ : ℂ) * τ) ^ q ≠ 0 := pow_ne_zero _ hζ0
      rw [pow_add, mul_pow]
      field_simp
      ring
    rw [this]
    ring
  rw [hdiff]
  unfold lauR lauRem
  rw [norm_mul, norm_mul, norm_inv, norm_pow, hζn]
  have hb := circle_remainder_bound hR (F.hbodyC x hx) (F.hbodyD x hx) hM0 hM hζR (q + N)
  rw [hζn] at hb
  have hρτ : 0 < ρ * ‖τ‖ := mul_pos hρ (norm_pos_iff.mpr hτ0)
  calc ‖τ‖ * ((ρ * ‖τ‖) ^ q)⁻¹ * ‖F.body x ((ρ : ℂ) * τ) - ∑ j ∈ range (q + N), F.coeff x j * ((ρ : ℂ) * τ) ^ j‖
      ≤ ‖τ‖ * ((ρ * ‖τ‖) ^ q)⁻¹ * (2 * M * (ρ * ‖τ‖ / F.R) ^ (q + N)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2 * M * ‖τ‖ ^ (N + 1) / F.R ^ (q + N)) * ρ ^ N := by
        have h1 : (ρ * ‖τ‖) ^ q ≠ 0 := pow_ne_zero _ hρτ.ne'
        have h2 : F.R ^ (q + N) ≠ 0 := pow_ne_zero _ hR.ne'
        rw [div_pow, pow_add (ρ * ‖τ‖)]
        field_simp
        ring

/-- The exact form of the cumulative integral (the identity behind `cum_exp`). -/
theorem cum_identity (F : CircleFam E) (q N : ℕ) {x : E} (hx : x ∈ F.C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ =
      (∑ j ∈ Finset.Ico 1 q, (F.lcoef q x j / (j : ℂ)) * (δ : ℂ) ^ (-(j : ℤ))) +
        (-(lauConst q (F.lcoef q x)) + ∫ ρ in (0 : ℝ)..1, F.cA q x ρ) * (δ : ℂ) ^ (0 : ℤ) +
        (-(lauLogCoeff q (F.lcoef q x))) * (Real.log δ : ℂ) +
        (∑ k ∈ Finset.range N, (-(F.coeff x (q + k) * F.τs x ^ (k + 1)) / ((k : ℂ) + 1)) * (δ : ℂ) ^ ((k : ℤ) + 1)) -
        ∫ ρ in (0 : ℝ)..δ, (F.cA q x ρ - ∑ k ∈ Finset.range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k) := by
  have hcAc : ContinuousOn (F.cA q x) (Set.Icc 0 1) := F.cA_cont q hx
  have hcAi : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (F.cA q x) volume a b := fun a b ha hb =>
    (hcAc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0δ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδm : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.le, hδ1⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- (1) the decomposition of the integrand
  have hdec : ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ =
      ∫ ρ in δ..1, ((∑ m ∈ range q, F.lcoef q x m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + F.cA q x ρ) := by
    refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
    rw [Set.uIcc_of_le hδ1] at hρ
    exact F.lauG_decomp q hx (lt_of_lt_of_le hδ hρ.1) hρ.2
  rw [hdec, lau_identity (F.lcoef q x) (hcAc.mono Set.Ioc_subset_Icc_self) hδ hδ1]
  -- (2) split `∫_δ^1 = ∫_0^1 - ∫_0^δ`
  have hsplit : ∫ ρ in δ..1, F.cA q x ρ = (∫ ρ in (0 : ℝ)..1, F.cA q x ρ) - ∫ ρ in (0 : ℝ)..δ, F.cA q x ρ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcAi 0 δ h0δ hδm) (hcAi δ 1 hδm h1m)]
    ring
  -- (3) the Taylor part
  have hT : ∀ k : ℕ, ∫ ρ in (0 : ℝ)..δ, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k =
      F.coeff x (q + k) * F.τs x ^ (k + 1) * ((δ : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have : ∫ ρ in (0 : ℝ)..δ, ((ρ : ℂ)) ^ k = ((∫ ρ in (0 : ℝ)..δ, ρ ^ k : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp
    rw [this, integral_pow]
    push_cast
    ring
  have hTsum : ∫ ρ in (0 : ℝ)..δ, ∑ k ∈ Finset.range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k =
      ∑ k ∈ Finset.range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * ((δ : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => hT k
    · intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsubint : ∫ ρ in (0 : ℝ)..δ, (F.cA q x ρ - ∑ k ∈ Finset.range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k) =
      (∫ ρ in (0 : ℝ)..δ, F.cA q x ρ) - ∑ k ∈ Finset.range N,
        F.coeff x (q + k) * F.τs x ^ (k + 1) * ((δ : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) := by
    rw [intervalIntegral.integral_sub (hcAi 0 δ h0δ hδm), hTsum]
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hsubint, hsplit]
  -- (4) the principal part
  have hprin : lauPrincipal q (F.lcoef q x) δ =
      ∑ j ∈ Finset.Ico 1 q, (F.lcoef q x j / (j : ℂ)) * (δ : ℂ) ^ (-(j : ℤ)) := by
    unfold lauPrincipal
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_neg, zpow_natCast, Complex.ofReal_inv, inv_pow]
  rw [hprin]
  have hsum2 : ∑ k ∈ Finset.range N, (-(F.coeff x (q + k) * F.τs x ^ (k + 1)) / ((k : ℂ) + 1)) *
      (δ : ℂ) ^ ((k : ℤ) + 1) = -∑ k ∈ Finset.range N,
        F.coeff x (q + k) * F.τs x ^ (k + 1) * ((δ : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (δ : ℂ) ^ ((k : ℤ) + 1) = (δ : ℂ) ^ (k + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [this]; ring
  rw [hsum2, zpow_zero]
  ring

/-- The coefficients of the expansion of the cumulative integral. -/
noncomputable def cumC (F : CircleFam E) (q N : ℕ) (x : E) : ℤ → ℂ := fun m =>
  (∑ j ∈ Finset.Ico 1 q, (Pi.single (-(j : ℤ)) (F.lcoef q x j / (j : ℂ)) : ℤ → ℂ) m) +
    (Pi.single (0 : ℤ) (-(lauConst q (F.lcoef q x)) + ∫ ρ in (0 : ℝ)..1, F.cA q x ρ) : ℤ → ℂ) m +
    ∑ k ∈ Finset.range N, (Pi.single ((k : ℤ) + 1)
      (-(F.coeff x (q + k) * F.τs x ^ (k + 1)) / ((k : ℂ) + 1)) : ℤ → ℂ) m

/-- The logarithm coefficients of the expansion of the cumulative integral. -/
noncomputable def cumD (F : CircleFam E) (q : ℕ) (x : E) : ℤ → ℂ :=
  (Pi.single (0 : ℤ) (-(lauLogCoeff q (F.lcoef q x))) : ℤ → ℂ)

theorem cum_exp (F : CircleFam E) (q N : ℕ) {x : E} (hx : x ∈ F.C) :
    Exp (fun δ => ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) (cumC F q N x) (cumD F q x) ((N : ℤ) + 1) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ τ : ℂ, ‖τ‖ = F.R → ‖F.body x τ‖ ≤ M := by
    have hcs : ContinuousOn (F.body x) (Metric.sphere (0 : ℂ) F.R) :=
      (F.hbodyC x hx).mono Metric.sphere_subset_closedBall
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) F.R).exists_bound_of_continuousOn hcs
    exact ⟨M, fun τ hτ => hM τ (by simpa using hτ)⟩
  set M' : ℝ := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hMb : ∀ τ : ℂ, ‖τ‖ = F.R → ‖F.body x τ‖ ≤ M' := fun τ hτ => (hM τ hτ).trans (le_max_left _ _)
  set C₀ : ℝ := 2 * M' * ‖F.τs x‖ ^ (N + 1) / F.R ^ (q + N) with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    have := F.hR
    positivity
  set r : ℤ := (N : ℤ) + 1 with hr
  have P1 := exp_finsetSum (Finset.Ico 1 q)
    (fun j δ => (F.lcoef q x j / (j : ℂ)) * (δ : ℂ) ^ (-(j : ℤ)))
    (fun j => (Pi.single (-(j : ℤ)) (F.lcoef q x j / (j : ℂ)) : ℤ → ℂ)) (fun j => fun _ => (0 : ℂ)) r
    (fun j _ => exp_monomial _ _ _)
  have P2 := exp_monomial (0 : ℤ) (-(lauConst q (F.lcoef q x)) + ∫ ρ in (0 : ℝ)..1, F.cA q x ρ) r
  have P3 := exp_logmono (-(lauLogCoeff q (F.lcoef q x))) r
  have P4 := exp_finsetSum (Finset.range N)
    (fun k δ => (-(F.coeff x (q + k) * F.τs x ^ (k + 1)) / ((k : ℂ) + 1)) * (δ : ℂ) ^ ((k : ℤ) + 1))
    (fun k => (Pi.single ((k : ℤ) + 1) (-(F.coeff x (q + k) * F.τs x ^ (k + 1)) / ((k : ℂ) + 1)) : ℤ → ℂ))
    (fun k => fun _ => (0 : ℂ)) r (fun k _ => exp_monomial _ _ _)
  have P5 := exp_of_bound (f := fun δ : ℝ => -∫ ρ in (0 : ℝ)..δ,
      (F.cA q x ρ - ∑ k ∈ Finset.range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k))
    (r := r) (C := C₀) (fun δ hδ hδ1 => by
      rw [norm_neg]
      have hcAc : ContinuousOn (F.cA q x) (Set.Icc 0 1) := F.cA_cont q hx
      have hint : IntervalIntegrable (fun ρ : ℝ => C₀ * ρ ^ N) volume 0 δ :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hδ.le
        (f := fun ρ => F.cA q x ρ - ∑ k ∈ Finset.range N, F.coeff x (q + k) * F.τs x ^ (k + 1) * (ρ : ℂ) ^ k)
        (g := fun ρ : ℝ => C₀ * ρ ^ N)
        (Filter.Eventually.of_forall fun ρ hρ => cA_taylor_bound F q N hx hM0 hMb hρ.1 (hρ.2.trans hδ1))
        hint
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hz : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hr, hz, zpow_natCast]
      simp only [zero_pow (Nat.succ_ne_zero N), sub_zero]
      have h2 : δ ^ (N + 1) / ((N : ℝ) + 1) ≤ δ ^ (N + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        nlinarith [pow_pos hδ (N + 1)]
      exact mul_le_mul_of_nonneg_left h2 hC₀0)
  have hsum := exp_add (exp_add (exp_add (exp_add P1 P2) P3) P4) P5
  simp only [min_self] at hsum
  refine exp_congr (fun δ hδ hδ1 => ?_) (fun m => ?_) (fun m => ?_) hsum
  · rw [cum_identity F q N hx hδ hδ1]
    ring
  · simp only [cumC]
    ring
  · simp only [cumD, Finset.sum_const_zero]
    ring

end CatalanCore.Uniform.Decay.Machine.Eval
