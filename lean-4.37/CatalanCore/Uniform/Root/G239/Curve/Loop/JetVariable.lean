module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

noncomputable def Jet.Realizes.variable {n : ℕ} {bases : Powers} {width scale : ℕ}
    {p radius : Poly} {f r : ℂ → ℂ}
    (hp : Compact.Realizes bases width p f) (hr : Compact.Realizes bases width radius r)
    (hD : 0<p.denominator.value bases) (hR : 0<radius.denominator.value bases)
    (hs : 0<scale) (j : Fin n) :
    (Jet.variable n bases scale p radius j.val).Realizes n bases width scale
      (fun η z => f z+(η j:ℂ)*r z) := by
  classical
  refine ⟨f,(fun i z => if i=j then r z else 0),
    (fun i => if i=j then radius else Poly.constant (0,0)),?_,hp,?_,?_,?_,?_⟩
  · apply List.ext_getElem <;> simp [Jet.variable,Fin.ext_iff]
  · intro i
    by_cases hij : i=j
    · simpa only [hij,↓reduceIte] using hr
    · simpa only [hij,↓reduceIte] using realizes_zero bases width
  · intro z hz
    exact hp.norm_le_normUpper hD hs z hz
  · intro z hz
    simpa [Jet.variable,apply_ite] using
      hr.norm_le_normUpper hR hs z hz
  · intro η hη z hz
    have he : affineLinear (fun i => if i=j then r z else 0) η=(η j:ℂ)*r z := by
      simp [affineLinear,mul_ite]
    rw [he]
    simp [Jet.variable]

#print axioms Jet.Realizes.variable
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
