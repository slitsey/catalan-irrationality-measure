module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.CheckFacts
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.DerivativeMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.G239RootMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open G239

noncomputable def derivativeFunction (p : Kernel.Poly) (z : ℂ) : ℂ :=
  (((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative).map Complex.ofRealHom).eval
    (1/2+(z+z⁻¹)/4)/(2*(unitScale:ℂ))

noncomputable def heightFunctions (n : ℕ) (u0 u1 u3 q0 q1 : Kernel.Poly) :
    List ((Fin 8 → ℝ) → ℂ → ℂ) :=
  let p := parameterFunctions unitBases unitCentre familyDelta
  heightTerms (parameterOperations 8 unitBases) n p.w p.yw
    (fun _ z => circleInput u0 z) (fun _ z => circleInput u1 z) (fun _ z => circleInput u3 z)
    (fun _ z => circleInput q0 z) (fun _ z => circleInput q1 z)
    (fun _ z => derivativeFunction q0 z) (fun _ z => derivativeFunction q1 z)

 theorem input_constant_meaning (p : Kernel.Poly) (hp : p.valid=true) :
    Nonempty ((Jet.constant 8 unitBases unitScale (Poly.input 2048 p ⟨1,0,0,1⟩)).Realizes
      8 unitBases 2048 unitScale (fun _ z => circleInput p z)) := by
  have hr : Realizes unitBases 2048 (Poly.input 2048 p ⟨1,0,0,1⟩) (circleInput p) := by
    refine (realizes_input unitBases 2048 p ⟨1,0,0,1⟩ (by decide) hp).congr ?_
    intro z hz
    simp [circleInput,Powers.value,unitBases]
  exact ⟨Jet.Realizes.constant 8 hr
    (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) unitScale_pos) unitScale_pos⟩

 theorem derivative_constant_meaning (p : Kernel.Poly) (hp : p.valid=true) (hpos : 0<p.pole)
    (hcheck : (realDerivative 2048 p).2=true) :
    Nonempty ((Jet.constant 8 unitBases unitScale (realDerivative 2048 p).1).Realizes
      8 unitBases 2048 unitScale (fun _ z => derivativeFunction p z)) := by
  exact ⟨Jet.Realizes.constant 8 (realDerivative_realizes unitBases 2048 unitScale p rfl rfl hp hpos hcheck)
    (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) unitScale_pos) unitScale_pos⟩

 theorem heightJets_meaning (n : ℕ) (u0 u1 u3 q0 q1 : Kernel.Poly)
    (h0 : u0.valid=true) (h1 : u1.valid=true) (h3 : u3.valid=true)
    (hq0 : q0.valid=true) (hq1 : q1.valid=true) (hp0 : 0<q0.pole) (hp1 : 0<q1.pole)
    (hd0 : (realDerivative 2048 q0).2=true) (hd1 : (realDerivative 2048 q1).2=true) :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      (heightJets unitBases 2048 unitScale n familyParameterJets.w familyParameterJets.yw u0 u1 u3 q0 q1)
      (heightFunctions n u0 u1 u3 q0 q1) := by
  let H := jetOperations_relates 8 unitBases 2048 unitScale (by decide) (by decide) (by decide)
    unitScale_pos rfl unitScale_pos
  obtain ⟨_,_,_,_,hw,hy⟩ := parameterJets_meaning unitBases 2048 unitScale unitCentre familyDelta
    (by decide) (by decide) (by decide) unitScale_pos unitScale_pos
  exact H.heightTerms n hw hy (input_constant_meaning u0 h0) (input_constant_meaning u1 h1)
    (input_constant_meaning u3 h3) (input_constant_meaning q0 hq0) (input_constant_meaning q1 hq1)
    (derivative_constant_meaning q0 hq0 hp0 hd0) (derivative_constant_meaning q1 hq1 hp1 hd1)

#print axioms heightJets_meaning
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
