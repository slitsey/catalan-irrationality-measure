module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineParameterJets
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.SharpOperationsSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ParameterMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def affineVariableFunction (bases : Powers) (c l δ : ℤ) (noiseDen : Powers)
    (j : Fin 8) : (Fin 8 → ℝ) → ℂ → ℂ :=
  let f := fun (η : Fin 8 → ℝ) (_ : ℂ) => constantValue bases ⟨0,0,0,1⟩ (c,0)+
    (η 0 : ℂ)*constantValue bases ⟨0,0,0,2⟩ (δ*l,0)
  if j.val=0 then f else fun η z => f η z+
    (constantValue bases ⟨0,0,0,0⟩ (0,0)+(η j : ℂ)*constantValue bases noiseDen (1,0))

noncomputable def affineVariableJet_meaning (bases : Powers) (width scale : ℕ)
    (c l δ : ℤ) (noiseDen : Powers) (j : Fin 8)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale) :
    (affineVariableJet bases width scale c l δ noiseDen j.val).Realizes 8 bases width scale
      (affineVariableFunction bases c l δ noiseDen j) := by
  have hbase := Jet.Realizes.variable
    (realizes_constant bases width (c,0) ⟨0,0,0,1⟩)
    (realizes_constant bases width (δ*l,0) ⟨0,0,0,2⟩)
    (Powers.value_pos bases _ ha hb hc hd) (Powers.value_pos bases _ ha hb hc hd) hs (0 : Fin 8)
  by_cases hj : j.val=0
  · simpa only [affineVariableJet,affineVariableFunction,hj,↓reduceIte,constantValue,Fin.val_zero] using hbase
  · have herr := Jet.Realizes.variable
      (realizes_constant bases width (0,0) ⟨0,0,0,0⟩)
      (realizes_constant bases width (1,0) noiseDen)
      (Powers.value_pos bases _ ha hb hc hd) (Powers.value_pos bases _ ha hb hc hd) hs j
    simpa only [affineVariableJet,affineVariableFunction,hj,↓reduceIte,constantValue,Fin.val_zero] using
      (hbase.add ha hb hc hd herr).normalize ha hb hc hd hs

#print axioms affineVariableJet_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
