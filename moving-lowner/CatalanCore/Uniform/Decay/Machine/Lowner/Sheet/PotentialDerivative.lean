module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialContinuous
public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Primitive

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem reflectedPotential_eq_primitive (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ)
    {z : ℂ} (hi : 0 ≤ z.im) (hz : z ∉ L.range) :
    reflectedPotential L ξ η J W z = (physicalPrimitive L ξ η J W z).re := by
  rw [reflectedPotential_eq_upper L ξ η J W hi]
  simp only [upperPotential, if_neg hz]

/-- The actual globally continuous real potential has the physical field derivative. -/
theorem reflectedPotential_hasFDerivAt (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {Θ W : ℂ → ℂ}
    (hW : ∀ w ∈ upper, HasDerivAt W (Θ w * deriv (projection ξ η) w) w)
    {z : ℂ} (hi : 0 < z.im) (hz : z ∉ L.range) :
    HasFDerivAt (reflectedPotential L ξ η J W)
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-2 * physicalTheta L ξ η J Θ z))) z := by
  have hh := LownerField.derivative_of_primitive L.isCompact_range.isClosed
    (u := reflectedPotential L ξ η J W) (F := physicalPrimitive L ξ η J W)
    (G := fun z => physicalTheta L ξ η J Θ z - (Real.pi : ℂ)*I)
    (fun z hi hz => reflectedPotential_eq_primitive L ξ η J W hi.le hz)
    (fun z hi hz => by simpa only [sub_add_cancel] using physicalPrimitive_hasDerivAt L hη ha hJ hW hz hi)
    z hi hz
  simpa only [sub_add_cancel] using hh

theorem reflectedPotential_zero_arc (L : AnalyticLeg) {ξ η J : ℝ}
    (hupper : ∀ z ∈ L.range, 0 ≤ z.im) {W : ℂ → ℂ} {z : ℂ} (hz : z ∈ L.range) :
    reflectedPotential L ξ η J W z = 0 := by
  rw [reflectedPotential_eq_upper L ξ η J W (hupper z hz)]
  simp only [upperPotential, if_pos hz]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedPotential_hasFDerivAt
