module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheck
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.SharpOperations

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def affineVariableJet (bases : Powers) (width scale : ℕ) (c l δ : ℤ)
    (noiseDen : Powers) (j : ℕ) : Jet :=
  let centre := Poly.constant (c,0) ⟨0,0,0,1⟩
  let slope := Poly.constant (δ*l,0) ⟨0,0,0,2⟩
  let v := Jet.variable 8 bases scale centre slope 0
  if j=0 then v else
    (v.add bases width (Jet.variable 8 bases scale (Poly.constant (0,0))
      (Poly.constant (1,0) noiseDen) j)).normalize bases width scale

def affineParameterJets (bases : Powers) (width scale limit : ℕ) (coords slopes : List ℤ)
    (δ : ℤ) (noiseDen : Powers) : ParameterJets :=
  let o := sharpOperations 8 bases width scale limit
  let v := fun i (j : Fin 8) => affineVariableJet bases width scale coords[i]! slopes[j.val]! δ noiseDen j.val
  let I := o.constant (0,1) ⟨0,0,0,0⟩
  ⟨v 0 0,v 1 1,v 2 2,v 3 3,o.add (v 6 4) (o.mul I (v 7 5)),
    o.add (v 8 6) (o.mul I (v 9 7))⟩

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
