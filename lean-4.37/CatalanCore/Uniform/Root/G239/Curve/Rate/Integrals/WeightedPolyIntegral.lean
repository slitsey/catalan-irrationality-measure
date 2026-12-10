module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedPolyDecode
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedCurveIntegral
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PolyHalfIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem weighted_packed_integral_bounds (right : Bool) {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    (weightedHalfLower right bases width scale p : ℝ)/(scale : ℝ)≤
      (∫ s in halfStart right..halfEnd right,
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases : ℝ)) ∧
    (∫ s in halfStart right..halfEnd right,
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases : ℝ))≤
      (weightedHalfUpper right bases width scale p : ℝ)/(scale : ℝ) := by
  have h := weighted_packed_coefficients_bounds right hp hcheck hs hd
  have hi := integral_weighted_listCurve right (p.denominator.value bases) p.pole 0 (realCoefficientList p.pole P)
  simp_rw [polynomial_realCurve_eq] at hi
  rw [←hi] at h
  exact h

#print axioms weighted_packed_integral_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
