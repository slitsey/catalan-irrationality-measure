module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow11Design (a : ℕ) : TranslatedArmDesign := trigammaSeventhsSubZeta2Arm a

theorem classDRow11_covers (a : ℕ) (ha : 1≤a) (hb : a≤6) : (classDRow11Design a).Covers := by
  interval_cases a <;> decide +kernel

theorem classDRow11_contentC (a : ℕ) (ha : 1≤a) (hb : a≤6) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow11Design a))
      (translatedType.template (classDRow11Design a).compile)
      (translatedType.window (classDRow11Design a))=some e) :
    ((translatedType.rootValue (classDRow11Design a) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow11Design a)
        (armScale (classDRow11Design a) k))
        (primeWindow (translatedType.window (classDRow11Design a))⁻¹ (armScale (classDRow11Design a) k))
        0 (armScale (classDRow11Design a) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow11Design a) (classDRow11_covers a ha hb) he

theorem classDRow11_kernel_to_m01 (a : ℕ) (ha : 1≤a) (hb : a≤6) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow11Design a))
      (translatedType.template (classDRow11Design a).compile)
      (translatedType.window (classDRow11Design a))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow11Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow11Design a) (classDRow11_covers a ha hb) N0))
      (armScale (classDRow11Design a)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow11Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow11Design a) (classDRow11_covers a ha hb) N0))
      (armScale (classDRow11Design a)) mu lo hi) :
    TranslatedM01Conclusion (classDRow11Design a) (translatedType.window (classDRow11Design a)) N0 center
      (translatedDesignM01Polynomial (classDRow11Design a) (classDRow11_covers a ha hb) N0)
      (translatedType.rootValue (classDRow11Design a) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow11Design a) (classDRow11_covers a ha hb)
    N0 center e he hDecay hNV

#print axioms classDRow11_covers
#print axioms classDRow11_contentC
#print axioms classDRow11_kernel_to_m01
end CatalanCore.Uniform.ClassD
