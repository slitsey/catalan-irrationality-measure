module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CauchyAlgebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedTransform

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open scoped ComplexConjugate

/-- The actual traveller-oriented Im-W arc has the same charge as the
analytic tip-to-J leg with its cubic clock density. -/
theorem ClockedLift.transform_eq_upperArc {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) {γ : ℝ → ℂ} (hγm : Measurable γ) {a b : ℝ}
    (hab : a ≤ b) (hc : C.clock 1 = b-a)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ (b-C.clock t) = L.γ (t : ℂ)) (z : ℂ) :
    legTransform L (fun τ => C.p τ/(Real.pi : ℂ)) z = cauchyTransform (Energy.upperArc γ a b) z := by
  rw [upperArc_cauchy hγm hab]
  have he : (∫ u in (0 : ℝ)..C.clock 1, (z-γ (b-u))⁻¹) = ∫ t in a..b, (z-γ t)⁻¹ := by
    have hh := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => (z-γ t)⁻¹) (a := 0) (b := C.clock 1) b
    simpa only [hc,sub_sub_cancel,sub_zero] using hh
  rw [← he,← C.clock_substitution (fun u => (z-γ (b-u))⁻¹),← intervalIntegral.integral_smul]
  unfold legTransform kern
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [hγ t ht]
  have hp : (((C.p (t : ℂ)).re : ℝ) : ℂ) = C.p (t : ℂ) := by apply Complex.ext <;> simp [C.p_real t ht]
  simp only [Complex.real_smul,hp,div_eq_mul_inv]
  push_cast
  ring

theorem ClockedLift.reflected_transform_eq_upperArc {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) {γ : ℝ → ℂ} (hγm : Measurable γ) {a b : ℝ}
    (hab : a ≤ b) (hc : C.clock 1 = b-a)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ (b-C.clock t) = L.γ (t : ℂ)) (z : ℂ) :
    legTransform (reflectLeg L) (conjugateFunction (fun τ => C.p τ/(Real.pi : ℂ))) z =
      cauchyTransform ((Energy.upperArc γ a b).map conj) z := by
  rw [legTransform_reflected,C.transform_eq_upperArc hγm hab hc hγ,cauchyTransform_conjugate]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ClockedLift.transform_eq_upperArc
