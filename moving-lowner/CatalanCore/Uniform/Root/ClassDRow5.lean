module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow5Design (s : ℚ) : TranslatedArmDesign := chiThreeShiftTwoPi2Over27Arm s

theorem classDRow5_covers (s : ℚ) (hs : s=1/3 ∨ s=2/3) : (classDRow5Design s).Covers := by
  rcases hs with rfl | rfl <;> decide +kernel

theorem classDRow5_contentC (s : ℚ) (hs : s=1/3 ∨ s=2/3) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow5Design s))
      (translatedType.template (classDRow5Design s).compile)
      (translatedType.window (classDRow5Design s))=some e) :
    ((translatedType.rootValue (classDRow5Design s) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow5Design s)
        (armScale (classDRow5Design s) k))
        (primeWindow (translatedType.window (classDRow5Design s))⁻¹ (armScale (classDRow5Design s) k))
        0 (armScale (classDRow5Design s) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow5Design s) (classDRow5_covers s hs) he

theorem classDRow5_kernel_to_m01 (s : ℚ) (hs : s=1/3 ∨ s=2/3) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow5Design s))
      (translatedType.template (classDRow5Design s).compile)
      (translatedType.window (classDRow5Design s))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow5Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow5Design s) (classDRow5_covers s hs) N0))
      (armScale (classDRow5Design s)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow5Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow5Design s) (classDRow5_covers s hs) N0))
      (armScale (classDRow5Design s)) mu lo hi) :
    TranslatedM01Conclusion (classDRow5Design s) (translatedType.window (classDRow5Design s)) N0 center
      (translatedDesignM01Polynomial (classDRow5Design s) (classDRow5_covers s hs) N0)
      (translatedType.rootValue (classDRow5Design s) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow5Design s) (classDRow5_covers s hs)
    N0 center e he hDecay hNV

#print axioms classDRow5_covers
#print axioms classDRow5_contentC
#print axioms classDRow5_kernel_to_m01
end CatalanCore.Uniform.ClassD
