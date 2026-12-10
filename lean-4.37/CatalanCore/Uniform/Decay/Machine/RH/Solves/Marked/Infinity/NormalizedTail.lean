module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.TailData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

noncomputable def normalizedTail {P : Parameters} {C : Curve P} (A : DensityData C)
    (j : ℕ) (t k : ℂ) (o : Offset P) (a : Fin 2) (z : ℂ) : ℂ :=
  physicalTail A j t k o a z / exponential C j 2 z

theorem exponential_two_eq_inverseGauge {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    exponential C j 2 z = inverseGauge C j 2 z⁻¹ := by
  rw [inverseGauge_eq C j 2 (inv_ne_zero hz)]
  simp [normalizedExponential, nominalPower, sheetPower]

theorem normalizedTail_uniform_bound {P : Parameters} {C : Curve P} (A : DensityData C) :
    ∃ B > (0 : ℝ), ∀ j ≥ A.start, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ 1 →
      ∀ o a z, ‖z⁻¹‖ ≤ A.S / 8 → z.im ≠ 0 →
        ‖normalizedTail A j t k o a z‖ ≤ 2 * B * (A.densityLip j o a : ℝ) * A.M ^ j := by
  obtain ⟨B, hB, hbound⟩ := physicalTail_uniform_bound A
  refine ⟨B, hB, ?_⟩
  intro j hj t ht k hk o a z hz him
  have hz0 : z ≠ 0 := by intro he; simp [he] at him
  have hzS : ‖z⁻¹‖ ≤ A.S := by linarith [A.S_pos]
  have hE : ‖(exponential C j 2 z)⁻¹‖ ≤ A.M ^ j := by
    rw [exponential_two_eq_inverseGauge C j hz0]
    exact (A.gauge j 2 z⁻¹ hzS).2.2
  rw [normalizedTail, div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hbound j hj t ht k hk o a z hz him) hE (norm_nonneg _) (by positivity)

theorem normalizedTail_small {P : Parameters} (hP : Admissible P) {C : Curve P} (A : DensityData C)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o z, ‖z⁻¹‖ ≤ A.S / 8 → z.im ≠ 0 →
        ‖normalizedTail A j t k o 0 z‖ + ‖normalizedTail A j t k o 1 z‖ ≤ ε := by
  obtain ⟨B, hB, hbound⟩ := normalizedTail_uniform_bound A
  have hsmall : ∀ᶠ j : ℕ in atTop, ∀ o : Offset P, ∀ a : Fin 2,
      2 * B * (A.densityLip j o a : ℝ) * A.M ^ j < ε / 2 := by
    rw [Filter.eventually_all]
    intro o
    rw [Filter.eventually_all]
    intro a
    have ht := (A.densityLip_decay hP o a).const_mul (2 * B)
    simp only [mul_zero] at ht
    have he := ht.eventually (gt_mem_nhds (half_pos hε))
    simpa only [mul_assoc] using he
  filter_upwards [hsmall, eventually_ge_atTop A.start] with j hjSmall hj
  intro t ht k hk o z hz him
  have hk1 : ‖k‖ ≤ 1 := hk.trans (Real.exp_le_one_iff.mpr (by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith))
  have h0 := hbound j hj t ht k hk1 o 0 z hz him
  have h1 := hbound j hj t ht k hk1 o 1 z hz him
  have hs0 := hjSmall o 0
  have hs1 := hjSmall o 1
  linarith

#print axioms normalizedTail_small

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
