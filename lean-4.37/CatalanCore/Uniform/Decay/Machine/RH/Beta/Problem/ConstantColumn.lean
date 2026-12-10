module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnJump
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnBounds

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology Complex Bornology Metric

noncomputable def constantDensity (p : Tuple) (s : ℝ) : ℂ :=
  (s ^ p.b.toNat * (1 - s) ^ p.q.toNat : ℝ)

noncomputable def constantExtension (p : Tuple) (z : ℂ) : ℂ :=
  z ^ p.b.toNat * (1 - z) ^ p.q.toNat

noncomputable def constantColumn (p : Tuple) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal
    (constantDensity p) z

theorem integrable_constantDensity (p : Tuple) :
    Integrable (constantDensity p) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hc : Continuous (constantDensity p) := by unfold constantDensity; fun_prop
  exact hc.continuousOn.integrableOn_Icc

theorem constantDensity_eq_extension (p : Tuple) (s : ℝ) :
    constantDensity p s = constantExtension p (s : ℂ) := by
  unfold constantDensity constantExtension
  push_cast
  rfl

theorem differentiableOn_constantColumn (p : Tuple) :
    DifferentiableOn ℂ (constantColumn p) {z | z.im ≠ 0} := by
  intro z hz
  have hsep : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ) - z‖ := by
    apply ae_of_all
    intro s
    simpa only [sub_im, ofReal_im, zero_sub, abs_neg] using abs_im_le_norm ((s : ℂ) - z)
  exact ((hasDerivAt_cauchyAlong continuous_ofReal.aestronglyMeasurable
    (integrable_constantDensity p) (abs_pos.mpr hz) hsep).const_mul
    ((2 * Real.pi * I)⁻¹)).differentiableAt.differentiableWithinAt

theorem tendsto_constantColumn_zero (p : Tuple) : Tendsto (constantColumn p) (cobounded ℂ) (𝓝 0) := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  change Tendsto (fun z => (2 * Real.pi * I : ℂ)⁻¹ *
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (constantDensity p) z) _ _
  simpa only [mul_zero] using (tendsto_cauchyAlong_zero (integrable_constantDensity p) hsource).const_mul
    ((2 * Real.pi * I : ℂ)⁻¹)

theorem constantColumn_jump {p : Tuple} (hp : p.Adm) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → constantColumn p z = F z) ∧
      (z.im < 0 → constantColumn p z + z ^ p.b * (1 - z) ^ p.q = F z) := by
  classical
  let S : Set ℝ := Icc (0 : ℝ) 1
  have hI : Integrable (S.indicator (constantDensity p)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrable_constantDensity p)
  have hA : AnalyticAt ℂ (constantExtension p) (x : ℂ) :=
    (analyticAt_id.pow _).mul ((analyticAt_const.sub analyticAt_id).pow _)
  have hmatch : ∀ᶠ s : ℝ in 𝓝 x, S.indicator (constantDensity p) s = constantExtension p (s : ℂ) := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with s hs
    rw [Set.indicator_of_mem (Ioo_subset_Icc_self hs)]
    exact constantDensity_eq_extension p s
  obtain ⟨F, hF, hrel⟩ := cauchy_jump hI hA hmatch
  have hd : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hcancel : (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I) = 1 := inv_mul_cancel₀ hd
  refine ⟨fun z => (2 * Real.pi * I)⁻¹ * F z, analyticAt_const.mul hF, ?_⟩
  intro z
  constructor
  · intro hz
    have hh := (hrel z).1 hz
    rw [cauchy_indicator S measurableSet_Icc] at hh
    unfold constantColumn
    rw [hh]
  · intro hz
    have hh := (hrel z).2 hz
    rw [cauchy_indicator S measurableSet_Icc] at hh
    have hb : (p.b.toNat : ℤ) = p.b := Int.toNat_of_nonneg (by have h := hp.2.2.2.1; omega)
    have hq : (p.q.toNat : ℤ) = p.q := Int.toNat_of_nonneg (by have h := hp.2.2.2.2.1; omega)
    have hext : constantExtension p z = z ^ p.b * (1 - z) ^ p.q := by
      unfold constantExtension
      rw [← zpow_natCast, hb, ← zpow_natCast, hq]
    unfold constantColumn
    rw [hext] at hh
    linear_combination (2 * Real.pi * I : ℂ)⁻¹ * hh - z ^ p.b * (1 - z) ^ p.q * hcancel

theorem exists_lipschitz_constantDensity {p : Tuple} (hp : p.Adm) :
    ∃ L : NNReal, LipschitzOnWith L (constantDensity p) (Icc (0 : ℝ) 1) := by
  let Q : Polynomial ℂ := Polynomial.X ^ p.b.toNat * (1 - Polynomial.X) ^ (p.q.toNat - 1)
  obtain ⟨L, hL⟩ := exists_lipschitz_weighted_polynomial
    (f := fun _ : ℂ => (1 : ℂ)) (fun _ _ => analyticAt_const) continuousOn_const Q
  have hq : 1 ≤ p.q.toNat := by have h := hp.2.2.2.2.1; omega
  have heq (s : ℝ) : constantDensity p s = (1 - (s : ℂ)) * (1 : ℂ) * Q.eval (s : ℂ) := by
    have hpow : (1 - (s : ℂ)) ^ p.q.toNat =
        (1 - (s : ℂ)) ^ (p.q.toNat - 1) * (1 - (s : ℂ)) := by
      have hn : p.q.toNat - 1 + 1 = p.q.toNat := by omega
      simpa only [hn] using pow_succ (1 - (s : ℂ)) (p.q.toNat - 1)
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, constantDensity]
    push_cast
    rw [hpow]
    ring
  refine ⟨L, LipschitzOnWith.of_dist_le_mul (fun s hs u hu => ?_)⟩
  rw [heq s, heq u]
  exact hL.dist_le_mul s hs u hu

theorem constantColumn_local_bound {p : Tuple} (hp : p.Adm) :
    ∃ B : ℝ, ∀ z : ℂ, z.im ≠ 0 → ‖z‖ < 3 → ‖constantColumn p z‖ ≤ B := by
  obtain ⟨L, hL⟩ := exists_lipschitz_constantDensity hp
  have hb : p.b.toNat ≠ 0 := by have h := hp.2.2.2.1; omega
  have hq : p.q.toNat ≠ 0 := by have h := hp.2.2.2.2.1; omega
  have ha : constantDensity p 0 = 0 := by simp [constantDensity, hb]
  have hc : constantDensity p 1 = 0 := by simp [constantDensity, hq]
  obtain ⟨B, hB⟩ := cauchy_interval_lipschitz_bound (by norm_num : (0 : ℝ) ≤ 1) hL ha hc 4
  refine ⟨‖(2 * Real.pi * I : ℂ)⁻¹‖ * B, ?_⟩
  intro z hz hn
  unfold constantColumn cauchyAlong
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply hB z hz
  · simpa only [ofReal_zero, zero_sub, norm_neg] using (hn.le.trans (by norm_num : (3 : ℝ) ≤ 4))
  · have hh := norm_sub_le (1 : ℂ) z
    norm_num only [norm_one] at hh
    simpa only [ofReal_one] using (show ‖(1 : ℂ) - z‖ ≤ 4 by linarith)

#print axioms constantColumn_jump
#print axioms constantColumn_local_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
