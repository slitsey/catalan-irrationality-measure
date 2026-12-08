module

public import CatalanCore.Uniform.Decay.Machine.Gas.OfCharge.Basic
public import CatalanCore.Uniform.Decay.Machine.EPMeas

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory CatalanCore.Decay.ComplexEnergy

/-- No measurability obligation is added for curves defined by their charge. -/
theorem Curve.ofCharge_measurable {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) (k : Fin ep.nSp) :
    Measurable (C.u k) := by
  have hV : Measurable (fun z : ℂ => ep.gasV C.pt k (z,0,0)) := by
    simp only [EP.gasV, EP.bankField, Species.stripInc, if_true, Rat.cast_zero,
      zero_mul, add_zero, EP.image, hmap]
    refine (Complex.measurable_re.comp (EPField.potential_measurable _)).add
      (measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_))
    exact measurable_const.mul (PiecewiseMeasure.potential_measurable _ C.pt)
  convert (C.ofCharge_continuous hmap hu hball k).measurable.add hV using 1
  funext z
  simp only [Pi.add_apply, Curve.w]
  ring

#print axioms Curve.ofCharge_measurable

end CatalanCore.Uniform.Decay.Machine


