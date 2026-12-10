module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric Metric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Cancellation of a shared right factor, using only the two invertibilities needed. -/
theorem ratio_cancel {A B J : Mat} (hB : IsUnit B) (hBJ : IsUnit (B * J)) :
    (A * J) * (B * J)⁻¹ = A * B⁻¹ := by
  have hb := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hbj := Matrix.mul_nonsing_inv (B * J) ((Matrix.isUnit_iff_isUnit_det _).mp hBJ)
  calc
    (A * J) * (B * J)⁻¹ = A * (B⁻¹ * B) * J * (B * J)⁻¹ := by rw [hb]; simp
    _ = A * B⁻¹ * ((B * J) * (B * J)⁻¹) := by noncomm_ring
    _ = A * B⁻¹ := by rw [hbj]; simp

/-- The common monomial jump cancels in the model quotient, including its real boundary germ. -/
theorem Local.model_quotient_germ {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    (I : Fin 9) (x : ℝ) (hx : x ∈ C.interval I)
    (hxU : (x : ℂ) ∈ U) (hxV : (x : ℂ) ∈ V) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 →
      A.M κ t o parity z * (B.M κ t o parity z)⁻¹ = G z := by
  obtain ⟨GA, hGA, heA⟩ := A.model_germ hκ ht o parity I x hx hxU
  obtain ⟨GB, hGB, heB⟩ := B.model_germ hκ ht o parity I x hx hxV
  have hGBunit : IsUnit (GB x) :=
    B.model_germ_unit hκ ht o parity x hxV hxmark GB hGB
      (heB.mono fun z hz => hz.1)
  have hGAA : AnalyticAt ℂ GA (x : ℂ) := analyticAt_matrix_of_entries hGA
  have hGBA : AnalyticAt ℂ GB (x : ℂ) := analyticAt_matrix_of_entries hGB
  have hnearunit : ∀ᶠ z in 𝓝 (x : ℂ), IsUnit (GB z) :=
    hGBA.continuousAt.eventually (Units.isOpen.mem_nhds hGBunit)
  refine ⟨fun z => GA z * (GB z)⁻¹, hGAA.mul (analyticAt_matrix_inv hGBA hGBunit), ?_⟩
  filter_upwards [heA, heB, hnearunit, B.open_set.mem_nhds hxV] with z hzA hzB hzunit hzV
  intro him
  rcases lt_or_gt_of_ne him with hneg | hpos
  · rw [← hzA.2 hneg, ← hzB.2 hneg]
    exact (ratio_cancel (B.model_unit κ t hκ ht o parity z hzV him)
      (by rw [hzB.2 hneg]; exact hzunit)).symm
  · rw [← hzA.1 hpos, ← hzB.1 hpos]

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
