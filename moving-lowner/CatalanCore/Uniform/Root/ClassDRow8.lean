module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow8Design (a : ℕ) : TranslatedArmDesign := trigammaFifthsSubZeta2Arm a

theorem classDRow8_covers (a : ℕ) (ha : 1≤a) (hb : a≤4) : (classDRow8Design a).Covers := by
  interval_cases a <;> decide +kernel

theorem classDRow8_contentC (a : ℕ) (ha : 1≤a) (hb : a≤4) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow8Design a))
      (translatedType.template (classDRow8Design a).compile)
      (translatedType.window (classDRow8Design a))=some e) :
    ((translatedType.rootValue (classDRow8Design a) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow8Design a)
        (armScale (classDRow8Design a) k))
        (primeWindow (translatedType.window (classDRow8Design a))⁻¹ (armScale (classDRow8Design a) k))
        0 (armScale (classDRow8Design a) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow8Design a) (classDRow8_covers a ha hb) he

theorem classDRow8_kernel_to_m01 (a : ℕ) (ha : 1≤a) (hb : a≤4) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow8Design a))
      (translatedType.template (classDRow8Design a).compile)
      (translatedType.window (classDRow8Design a))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow8Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow8Design a) (classDRow8_covers a ha hb) N0))
      (armScale (classDRow8Design a)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow8Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow8Design a) (classDRow8_covers a ha hb) N0))
      (armScale (classDRow8Design a)) mu lo hi) :
    TranslatedM01Conclusion (classDRow8Design a) (translatedType.window (classDRow8Design a)) N0 center
      (translatedDesignM01Polynomial (classDRow8Design a) (classDRow8_covers a ha hb) N0)
      (translatedType.rootValue (classDRow8Design a) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow8Design a) (classDRow8_covers a ha hb)
    N0 center e he hDecay hNV

#print axioms classDRow8_covers
#print axioms classDRow8_contentC
#print axioms classDRow8_kernel_to_m01
end CatalanCore.Uniform.ClassD
