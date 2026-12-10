module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.UnitArithmetic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem unitCheck_integral_checks {n : ℕ} {bases : Powers} {width scale : ℕ}
    {d : NormalizedData Jet} {v : List Jet} {k : Fin 4} {anchor height : Poly} {power : ℕ}
    {U J : Kernel.Poly} {b : Thresholds}
    (hc : unitCheck n bases width scale d v k anchor height power U J b=true) :
    let values := rootValues n bases width scale d v k anchor height power U J
    let w := integralWeight bases width height power
    let centre := ((Poly.input width U ⟨1,0,0,1⟩).add bases width values.residual.centre.neg).mul w
    let main := (values.residual.first.getD 0 (Poly.constant (0,0))).neg.mul w
    Whole.boundsCheck bases width scale centre b.centreIntegral.1 b.centreIntegral.2 b.integralDenominator=true ∧
    Whole.boundsCheck bases width scale main b.mainIntegral.1 b.mainIntegral.2 b.integralDenominator=true := by
  have h := hc
  simp only [unitCheck,Bool.and_eq_true] at h
  exact ⟨h.1.2,h.2⟩

#print axioms unitCheck_integral_checks
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic
