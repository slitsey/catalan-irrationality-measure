module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineJetMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def affineParameterFunctions (bases : Powers) (coords slopes : List ℤ)
    (δ : ℤ) (noiseDen : Powers) : ParameterFunctions 8 :=
  let f := fun i (j : Fin 8) => affineVariableFunction bases coords[i]! slopes[j.val]! δ noiseDen j
  let I := constantValue bases ⟨0,0,0,0⟩ (0,1)
  ⟨f 0 0,f 1 1,f 2 2,f 3 3,
    (fun η z => f 6 4 η z+I*f 7 5 η z),(fun η z => f 8 6 η z+I*f 9 7 η z)⟩

theorem affineParameterJets_meaning (bases : Powers) (width scale limit : ℕ)
    (coords slopes : List ℤ) (δ : ℤ) (noiseDen : Powers)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (ha2 : bases.a=2) (hs : 0<scale) :
    let p := affineParameterJets bases width scale limit coords slopes δ noiseDen
    let f := affineParameterFunctions bases coords slopes δ noiseDen
    Nonempty (p.v0.Realizes 8 bases width scale f.v0) ∧
    Nonempty (p.v1.Realizes 8 bases width scale f.v1) ∧
    Nonempty (p.v2.Realizes 8 bases width scale f.v2) ∧
    Nonempty (p.v3.Realizes 8 bases width scale f.v3) ∧
    Nonempty (p.w.Realizes 8 bases width scale f.w) ∧
    Nonempty (p.yw.Realizes 8 bases width scale f.yw) := by
  have hv (i : ℕ) (j : Fin 8) := affineVariableJet_meaning bases width scale coords[i]! slopes[j.val]!
    δ noiseDen j ha hb hc hd hs
  have h := sharpOperations_relates 8 bases width scale limit ha hb hc hd ha2 hs
  refine ⟨⟨hv 0 0⟩,⟨hv 1 1⟩,⟨hv 2 2⟩,⟨hv 3 3⟩,?_,?_⟩
  · simpa only [affineParameterJets,affineParameterFunctions,constantValue,parameterOperations,Fin.val_zero,Fin.val_ofNat] using
      h.add ⟨hv 6 4⟩ (h.mul (h.constant (0,1) ⟨0,0,0,0⟩) ⟨hv 7 5⟩)
  · simpa only [affineParameterJets,affineParameterFunctions,constantValue,parameterOperations,Fin.val_zero,Fin.val_ofNat] using
      h.add ⟨hv 8 6⟩ (h.mul (h.constant (0,1) ⟨0,0,0,0⟩) ⟨hv 9 7⟩)

#print axioms affineParameterJets_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
