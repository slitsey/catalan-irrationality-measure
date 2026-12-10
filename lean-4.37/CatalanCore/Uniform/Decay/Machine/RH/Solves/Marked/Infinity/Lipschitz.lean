module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Controls

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

noncomputable def DensityData.densityLip {P : Parameters} {C : Curve P} (A : DensityData C)
    (j : ℕ) (o : Offset P) (a : Fin 2) : NNReal :=
  ⟨densityMajorant P A.M A.K A.S j o a / (A.S / 2), div_nonneg
    (densityMajorant_nonneg P (zero_le_one.trans A.M_one) (zero_le_one.trans A.K_one) A.S_pos.le j o a)
    (half_pos A.S_pos).le⟩

theorem DensityData.density_lipschitz {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) :
    LipschitzOnWith (A.densityLip j o a) (chartDensity C j o a) (ball (0 : ℂ) (A.S / 2)) := by
  have h2 : 2 * (A.S / 2) = A.S := by ring
  apply analytic_lipschitz_half_ball (half_pos A.S_pos)
    (densityMajorant_nonneg P (zero_le_one.trans A.M_one) (zero_le_one.trans A.K_one) A.S_pos.le j o a)
  · rw [h2]
    exact A.density_analytic hj o a
  · rw [h2]
    intro w hw
    have hn : ‖w‖ < A.S := by simpa only [mem_ball, dist_zero_right] using hw
    exact A.density_bound hj o a hn.le

theorem DensityData.reflected_analytic {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) :
    AnalyticOnNhd ℂ (fun w => chartDensity C j o a (-w)) (ball (0 : ℂ) A.S) := by
  intro w hw
  have hn : -w ∈ ball (0 : ℂ) A.S := by simpa only [mem_ball, dist_zero_right, norm_neg] using hw
  exact (A.density_analytic hj o a (-w) hn).comp (f := fun z : ℂ => -z) analyticAt_id.neg

theorem DensityData.reflected_lipschitz {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) :
    LipschitzOnWith (A.densityLip j o a) (fun w => chartDensity C j o a (-w))
      (ball (0 : ℂ) (A.S / 2)) := by
  have h2 : 2 * (A.S / 2) = A.S := by ring
  apply analytic_lipschitz_half_ball (half_pos A.S_pos)
    (densityMajorant_nonneg P (zero_le_one.trans A.M_one) (zero_le_one.trans A.K_one) A.S_pos.le j o a)
  · rw [h2]
    exact A.reflected_analytic hj o a
  · rw [h2]
    intro w hw
    apply A.density_bound hj o a
    have hn : ‖w‖ < A.S := by simpa only [mem_ball, dist_zero_right] using hw
    simpa only [norm_neg] using hn.le

theorem DensityData.densityLip_decay {P : Parameters} {C : Curve P} (A : DensityData C)
    (hP : Admissible P) (o : Offset P) (a : Fin 2) :
    Tendsto (fun j : ℕ => (A.densityLip j o a : ℝ) * A.M ^ j) atTop (𝓝 0) := by
  have ht := (A.majorant_decay hP o a).div_const (A.S / 2)
  simp only [zero_div] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => by
    change densityMajorant P A.M A.K A.S j o a * A.M ^ j / (A.S / 2) =
      (densityMajorant P A.M A.K A.S j o a / (A.S / 2)) * A.M ^ j
    ring)

#print axioms DensityData.density_lipschitz
#print axioms DensityData.densityLip_decay

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
