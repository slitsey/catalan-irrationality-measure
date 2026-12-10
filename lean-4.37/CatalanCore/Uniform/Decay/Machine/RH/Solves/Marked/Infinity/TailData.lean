module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Lipschitz
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.TwoTails
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.ExteriorJump

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

theorem DensityData.source {P : Parameters} {C : Curve P} (A : DensityData C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (A.S / 4)) : (t : ℂ) ∈ ball (0 : ℂ) (A.S / 2) := by
  simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  linarith [ht.2, A.S_pos]

theorem DensityData.density_analytic_half {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) :
    AnalyticOnNhd ℂ (chartDensity C j o a) (ball (0 : ℂ) (A.S / 2)) :=
  (A.density_analytic hj o a).mono (ball_subset_ball (by linarith [A.S_pos]))

theorem DensityData.reflected_analytic_half {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) :
    AnalyticOnNhd ℂ (fun w => chartDensity C j o a (-w)) (ball (0 : ℂ) (A.S / 2)) :=
  (A.reflected_analytic hj o a).mono (ball_subset_ball (by linarith [A.S_pos]))

noncomputable def physicalTail {P : Parameters} {C : Curve P} (A : DensityData C)
    (j : ℕ) (t k : ℂ) (o : Offset P) (a : Fin 2) (z : ℂ) : ℂ :=
  rowPhase C j a * twoTails (chartDensity C j o a) (A.S / 4) (positiveWeight t k a) (-1 / 2) z

theorem physicalTail_holo {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (t k : ℂ) (o : Offset P) (a : Fin 2) :
    DifferentiableOn ℂ (physicalTail A j t k o a) {z | z.im ≠ 0} := by
  exact (twoTails_holo (by linarith [A.S_pos]) (fun _ ht => A.source ht)
    (A.density_analytic_half hj o a) (A.reflected_analytic_half hj o a)
    (positiveWeight t k a) (-1 / 2)).const_mul (rowPhase C j a)

theorem physicalTail_limit {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (t k : ℂ) (o : Offset P) (a : Fin 2) :
    Tendsto (physicalTail A j t k o a) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := (twoTails_limit (by linarith [A.S_pos]) isOpen_ball (by simp [A.S_pos])
    (fun _ ht => A.source ht) (A.density_analytic_half hj o a) (A.reflected_analytic_half hj o a)
    (A.density_zero hj o a) (A.density_lipschitz hj o a) (A.reflected_lipschitz hj o a)
    (positiveWeight t k a) (-1 / 2)).const_mul (rowPhase C j a)
  simp only [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall (fun _ => rfl))

theorem physicalTail_uniform_bound {P : Parameters} {C : Curve P} (A : DensityData C) :
    ∃ B > (0 : ℝ), ∀ j ≥ A.start, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ 1 →
      ∀ o a z, ‖z⁻¹‖ ≤ A.S / 8 → z.im ≠ 0 →
        ‖physicalTail A j t k o a z‖ ≤ 2 * B * (A.densityLip j o a : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := tailPrimitive_uniform_bound (show 0 < A.S / 4 by linarith [A.S_pos])
  refine ⟨B, hB, ?_⟩
  intro j hj t ht k hk o a z hz him
  have hzB : z⁻¹ ∈ ball (0 : ℂ) (A.S / 2) := by
    simp only [mem_ball, dist_zero_right]
    linarith [A.S_pos]
  have hzN : ‖(-z)⁻¹‖ ≤ A.S / 8 := by simpa only [inv_neg, norm_neg] using hz
  have hzNB : (-z)⁻¹ ∈ ball (0 : ℂ) (A.S / 2) := by
    simpa only [inv_neg, norm_neg, mem_ball, dist_zero_right] using hzB
  have himN : (-z).im ≠ 0 := by simpa only [Complex.neg_im, neg_ne_zero] using him
  have hP := hbound isOpen_ball (by simp [A.S_pos]) (fun _ ht => A.source ht)
    (A.density_analytic_half hj o a) (A.density_zero hj o a) (A.density_lipschitz hj o a)
    z hzB (by linarith) him
  have hN := hbound isOpen_ball (by simp [A.S_pos]) (fun _ ht => A.source ht)
    (A.reflected_analytic_half hj o a) (by simpa only [neg_zero] using A.density_zero hj o a)
    (A.reflected_lipschitz hj o a) (-z) hzNB (by linarith) himN
  rw [physicalTail, norm_mul, rowPhase_norm, one_mul]
  exact (twoTails_norm_le (positiveWeight_norm ht hk a) (by norm_num) hP hN).trans_eq (by ring)

#print axioms physicalTail_limit
#print axioms physicalTail_uniform_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
