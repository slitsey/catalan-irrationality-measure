module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RootReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperLens
@[expose] public section
set_option autoImplicit false
open Complex Set
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem signedOpening_reflection {V : Set ℂ} (hV : V ⊆ {z : ℂ | 0 < z.im})
    {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    signedOpening V (star v) (star z) = -star (signedOpening V v z) := by
  have hs : star z ∉ V := by intro hh; have h := hV hh; simp only [mem_setOf_eq,Complex.star_def,Complex.conj_im] at h; linarith
  by_cases hm : z ∈ V <;>
    simp only [signedOpening,hs,ite_false,star_star,hm,ite_true,star_neg,star_inv₀,neg_neg,star_zero,neg_zero]

theorem signedOpening_reflection_neg {V : Set ℂ} (hV : V ⊆ {z : ℂ | 0 < z.im})
    {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    signedOpening V (-star v) (star z) = star (signedOpening V v z) := by
  have hs : star z ∉ V := by intro hh; have h := hV hh; simp only [mem_setOf_eq,Complex.star_def,Complex.conj_im] at h; linarith
  by_cases hm : z ∈ V <;>
    simp only [signedOpening,hs,ite_false,star_star,hm,ite_true,star_neg,star_inv₀,inv_neg,neg_neg,star_zero]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
