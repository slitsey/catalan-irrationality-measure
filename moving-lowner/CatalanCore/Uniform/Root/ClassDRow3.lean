module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow3Design (s : ℚ) : TranslatedArmDesign := chiThreeShiftPi2Over18Arm s

theorem classDRow3_covers (s : ℚ) (hs : s=1/3 ∨ s=2/3) : (classDRow3Design s).Covers := by
  rcases hs with rfl | rfl <;> decide +kernel

theorem classDRow3_contentC (s : ℚ) (hs : s=1/3 ∨ s=2/3) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow3Design s))
      (translatedType.template (classDRow3Design s).compile)
      (translatedType.window (classDRow3Design s))=some e) :
    ((translatedType.rootValue (classDRow3Design s) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow3Design s)
        (armScale (classDRow3Design s) k))
        (primeWindow (translatedType.window (classDRow3Design s))⁻¹ (armScale (classDRow3Design s) k))
        0 (armScale (classDRow3Design s) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow3Design s) (classDRow3_covers s hs) he

theorem classDRow3_kernel_to_m01 (s : ℚ) (hs : s=1/3 ∨ s=2/3) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow3Design s))
      (translatedType.template (classDRow3Design s).compile)
      (translatedType.window (classDRow3Design s))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow3Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow3Design s) (classDRow3_covers s hs) N0))
      (armScale (classDRow3Design s)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow3Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow3Design s) (classDRow3_covers s hs) N0))
      (armScale (classDRow3Design s)) mu lo hi) :
    TranslatedM01Conclusion (classDRow3Design s) (translatedType.window (classDRow3Design s)) N0 center
      (translatedDesignM01Polynomial (classDRow3Design s) (classDRow3_covers s hs) N0)
      (translatedType.rootValue (classDRow3Design s) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow3Design s) (classDRow3_covers s hs)
    N0 center e he hDecay hNV

#print axioms classDRow3_covers
#print axioms classDRow3_contentC
#print axioms classDRow3_kernel_to_m01
end CatalanCore.Uniform.ClassD
