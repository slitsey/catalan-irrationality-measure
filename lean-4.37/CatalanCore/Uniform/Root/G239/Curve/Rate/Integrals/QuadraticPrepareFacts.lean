module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticHeightCheck
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem quadraticRootPrepare_facts {bases : Powers} {width scale limit refined errorDen : ℕ}
    {cs : List Jet} {input : RootInput}
    (h : (quadraticRootPrepare bases width scale limit cs input refined errorDen).checked=true) :
    input.approximation.valid=true ∧ input.inverse.valid=true ∧
      input.approximation.bits=0 ∧ input.inverse.bits=0 ∧
      quadraticRootCondition scale input.radiusDenominator input.inverseDenominator refined errorDen
        (quadraticRootTerms (sharpOperations 8 bases width scale limit) cs
          (Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩))
          (Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)))=true := by
  simpa only [quadraticRootPrepare,Bool.and_eq_true,beq_iff_eq,and_assoc] using h

#print axioms quadraticRootPrepare_facts
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
