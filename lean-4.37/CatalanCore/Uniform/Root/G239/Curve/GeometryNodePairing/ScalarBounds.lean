module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ScalarCentres
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinFacts
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex PeriodSigns Arithmetic
open PeriodSigns.Arithmetic.Unit
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem join_middle_bounds :
    ‖seedTime unitScale joinApproximation 0-RateIntegrals.zeroMiddleCentre‖≤1/1000000 ∧
    ‖seedTime unitScale joinApproximation 1-RateIntegrals.halfMiddleCentre 3‖≤1/1000000 := by
  have hc : 0<scalarDifferences.1.denominator ∧ 0<scalarDifferences.2.denominator ∧
      1000000*pairL1 scalarDifferences.1.numerator≤ scalarDifferences.1.denominator ∧
      1000000*pairL1 scalarDifferences.2.numerator≤ scalarDifferences.2.denominator :=
    of_decide_eq_true scalarMiddle_checked
  have hpos : 0<2*unitScale := Nat.mul_pos (by norm_num) join_scale_positive
  have hd0 : scalarMiddleCentres.1.denominator≠0 :=
    by
      intro hh
      have hp : 0<2*unitScale*scalarMiddleCentres.1.denominator := hc.1
      simpa only [hh,mul_zero,lt_self_iff_false] using hp
  have hd1 : scalarMiddleCentres.2.denominator≠0 :=
    by
      intro hh
      have hp : 0<2*unitScale*scalarMiddleCentres.2.denominator := hc.2.1
      simpa only [hh,mul_zero,lt_self_iff_false] using hp
  have hv : joinApproximation.valid=true := by
    have h := joinRoot_checked
    simp only [joinRootCheck,Bool.and_eq_true] at h
    exact (unitCheck_spec _ _ _ _ _ _ _ _ h.1).1
  have he (start : Bool) : (endpointFraction joinApproximation start).value=
      seedTime unitScale joinApproximation (if start then 0 else 1) := by
    simpa only [endpointFraction,GaussianFraction.value,Nat.cast_mul,Nat.cast_ofNat,
      seedTime,G239.inputFunction,show G239.unitScale=unitScale from rfl] using
      (G239.inputFunction_endpoint joinApproximation hv rfl start).symm
  have h0 : scalarDifferences.1.value=
      seedTime unitScale joinApproximation 0-RateIntegrals.zeroMiddleCentre := by
    dsimp only [scalarDifferences]
    rw [fraction_sub_value _ _ (ne_of_gt hpos) hd0,he,scalar_centres_value.1]
    rfl
  have h1 : scalarDifferences.2.value=
      seedTime unitScale joinApproximation 1-RateIntegrals.halfMiddleCentre 3 := by
    dsimp only [scalarDifferences]
    rw [fraction_sub_value _ _ (ne_of_gt hpos) hd1,he,scalar_centres_value.2]
    rfl
  exact ⟨h0 ▸ fraction_norm_le _ hc.1 hc.2.2.1,h1 ▸ fraction_norm_le _ hc.2.1 hc.2.2.2⟩
#print axioms join_middle_bounds
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
