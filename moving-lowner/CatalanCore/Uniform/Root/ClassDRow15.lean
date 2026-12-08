module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow15Design (s : ℚ) : TranslatedArmDesign := catalanShiftFivePi2Over48Arm s

theorem classDRow15_covers (s : ℚ) (hs : s=1/4 ∨ s=3/4) : (classDRow15Design s).Covers := by
  rcases hs with rfl | rfl <;> decide +kernel

theorem classDRow15_contentC (s : ℚ) (hs : s=1/4 ∨ s=3/4) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow15Design s))
      (translatedType.template (classDRow15Design s).compile)
      (translatedType.window (classDRow15Design s))=some e) :
    ((translatedType.rootValue (classDRow15Design s) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow15Design s)
        (armScale (classDRow15Design s) k))
        (primeWindow (translatedType.window (classDRow15Design s))⁻¹ (armScale (classDRow15Design s) k))
        0 (armScale (classDRow15Design s) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow15Design s) (classDRow15_covers s hs) he

theorem classDRow15_kernel_to_m01 (s : ℚ) (hs : s=1/4 ∨ s=3/4) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow15Design s))
      (translatedType.template (classDRow15Design s).compile)
      (translatedType.window (classDRow15Design s))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow15Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow15Design s) (classDRow15_covers s hs) N0))
      (armScale (classDRow15Design s)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow15Design s)) N0 center
        (translatedDesignM01Polynomial (classDRow15Design s) (classDRow15_covers s hs) N0))
      (armScale (classDRow15Design s)) mu lo hi) :
    TranslatedM01Conclusion (classDRow15Design s) (translatedType.window (classDRow15Design s)) N0 center
      (translatedDesignM01Polynomial (classDRow15Design s) (classDRow15_covers s hs) N0)
      (translatedType.rootValue (classDRow15Design s) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow15Design s) (classDRow15_covers s hs)
    N0 center e he hDecay hNV

#print axioms classDRow15_covers
#print axioms classDRow15_contentC
#print axioms classDRow15_kernel_to_m01
end CatalanCore.Uniform.ClassD
