module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

noncomputable def Jet.Realizes.constant (n : ℕ) {bases : Powers} {width scale : ℕ} {p : Poly}
    {f : ℂ → ℂ} (hp : Compact.Realizes bases width p f)
    (hD : 0<p.denominator.value bases) (hs : 0<scale) :
    (Jet.constant n bases scale p).Realizes n bases width scale (fun _ z => f z) where
  centreFunction := f
  firstFunction := fun _ _ => 0
  firstPoly := fun _ => Poly.constant (0,0)
  first_eq := by simp [Jet.constant,List.ofFn_const]
  centre_enc := hp
  first_enc := fun _ => realizes_zero bases width
  centre_bound := fun z hz => hp.norm_le_normUpper hD hs z hz
  linear_bound := by simp [Jet.constant]
  remainder_bound := by simp [Jet.constant,affineLinear]

#print axioms Jet.Realizes.constant
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
