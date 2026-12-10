module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow13Design (a : ℕ) : TranslatedArmDesign := c5bTranslatedArm a

theorem classDRow13_covers (a : ℕ) (ha : 1≤a) (hb : a≤4) : (classDRow13Design a).Covers := by
  interval_cases a <;> decide +kernel

theorem classDRow13_contentC (a : ℕ) (ha : 1≤a) (hb : a≤4) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow13Design a))
      (translatedType.template (classDRow13Design a).compile)
      (translatedType.window (classDRow13Design a))=some e) :
    ((translatedType.rootValue (classDRow13Design a) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow13Design a)
        (armScale (classDRow13Design a) k))
        (primeWindow (translatedType.window (classDRow13Design a))⁻¹ (armScale (classDRow13Design a) k))
        0 (armScale (classDRow13Design a) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow13Design a) (classDRow13_covers a ha hb) he

theorem classDRow13_kernel_to_m01 (a : ℕ) (ha : 1≤a) (hb : a≤4) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow13Design a))
      (translatedType.template (classDRow13Design a).compile)
      (translatedType.window (classDRow13Design a))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow13Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow13Design a) (classDRow13_covers a ha hb) N0))
      (armScale (classDRow13Design a)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow13Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow13Design a) (classDRow13_covers a ha hb) N0))
      (armScale (classDRow13Design a)) mu lo hi) :
    TranslatedM01Conclusion (classDRow13Design a) (translatedType.window (classDRow13Design a)) N0 center
      (translatedDesignM01Polynomial (classDRow13Design a) (classDRow13_covers a ha hb) N0)
      (translatedType.rootValue (classDRow13Design a) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow13Design a) (classDRow13_covers a ha hb)
    N0 center e he hDecay hNV

#print axioms classDRow13_covers
#print axioms classDRow13_contentC
#print axioms classDRow13_kernel_to_m01
end CatalanCore.Uniform.ClassD
