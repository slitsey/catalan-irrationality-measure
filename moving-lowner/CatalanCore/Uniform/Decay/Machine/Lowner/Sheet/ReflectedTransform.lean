module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Reflection

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

theorem legTransform_reflected (L : AnalyticLeg) (h : ℂ → ℂ) (z : ℂ) :
    legTransform (reflectLeg L) (conjugateFunction h) z = conj (legTransform L h (conj z)) := by
  unfold legTransform kern
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp [reflectLeg,conjugateFunction,Function.comp_def]

theorem ClockedLift.reflected_transform_eq_arcCharge {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) {γ : ℝ → ℂ}
    (hm : AEMeasurable γ (volume.restrict (Icc (0 : ℝ) (C.clock 1))))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ (C.clock t) = L.γ (t : ℂ)) (z : ℂ) :
    legTransform (reflectLeg L) (conjugateFunction (fun τ => C.p τ/(Real.pi : ℂ))) z =
      cauchyTransform ((arcCharge γ (C.clock 1)).map conj) z := by
  rw [legTransform_reflected,C.transform_eq_arcCharge hm hγ,cauchyTransform_conjugate]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ClockedLift.reflected_transform_eq_arcCharge
