module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow4Design (s : ℚ) : TranslatedArmDesign := chiThreeShiftPi2Over27Arm s

theorem classDRow4_covers (s : ℚ) (hs : s=1/3 ∨ s=2/3) : (classDRow4Design s).Covers := by
  rcases hs with rfl | rfl <;> decide +kernel

theorem classDRow4_contentC (s : ℚ) (hs : s=1/3 ∨ s=2/3) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow4Design s))
      (translatedType.template (classDRow4Design s).compile)
      (translatedType.window (classDRow4Design s))=some e) :
    ((translatedType.rootValue (classDRow4Design s) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow4Design s)
        (armScale (classDRow4Design s) k))
        (primeWindow (translatedType.window (classDRow4Design s))⁻¹ (armScale (classDRow4Design s) k))
        0 (armScale (classDRow4Design s) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow4Design s) (classDRow4_covers s hs) he

theorem classDRow4_kernel_to_m01 (s : ℚ) (hs : s=1/3 ∨ s=2/3) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow4Design s))
      (translatedType.template (classDRow4Design s).compile)
      (translatedType.window (classDRow4Design s))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow4Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow4Design s) (classDRow4_covers s hs) N0))
      (armScale (classDRow4Design s)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow4Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow4Design s) (classDRow4_covers s hs) N0))
      (armScale (classDRow4Design s)) mu lo hi) :
    TranslatedM01Conclusion (classDRow4Design s) (translatedType.window (classDRow4Design s)) N0 center
      (translatedDesignM01Polynomial (classDRow4Design s) (classDRow4_covers s hs) N0)
      (translatedType.rootValue (classDRow4Design s) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow4Design s) (classDRow4_covers s hs)
    N0 center e he hDecay hNV

#print axioms classDRow4_covers
#print axioms classDRow4_contentC
#print axioms classDRow4_kernel_to_m01
end CatalanCore.Uniform.ClassD
