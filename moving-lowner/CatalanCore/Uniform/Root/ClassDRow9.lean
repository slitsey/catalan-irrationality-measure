module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow9Design (a : ℕ) : TranslatedArmDesign := trigammaFifthsSubHalfPi2Arm a

theorem classDRow9_covers (a : ℕ) (ha : 1≤a) (hb : a≤4) : (classDRow9Design a).Covers := by
  interval_cases a <;> decide +kernel

theorem classDRow9_contentC (a : ℕ) (ha : 1≤a) (hb : a≤4) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow9Design a))
      (translatedType.template (classDRow9Design a).compile)
      (translatedType.window (classDRow9Design a))=some e) :
    ((translatedType.rootValue (classDRow9Design a) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow9Design a)
        (armScale (classDRow9Design a) k))
        (primeWindow (translatedType.window (classDRow9Design a))⁻¹ (armScale (classDRow9Design a) k))
        0 (armScale (classDRow9Design a) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow9Design a) (classDRow9_covers a ha hb) he

theorem classDRow9_kernel_to_m01 (a : ℕ) (ha : 1≤a) (hb : a≤4) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow9Design a))
      (translatedType.template (classDRow9Design a).compile)
      (translatedType.window (classDRow9Design a))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow9Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow9Design a) (classDRow9_covers a ha hb) N0))
      (armScale (classDRow9Design a)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow9Design a)) N0 center
        (translatedDesignM01Polynomial (classDRow9Design a) (classDRow9_covers a ha hb) N0))
      (armScale (classDRow9Design a)) mu lo hi) :
    TranslatedM01Conclusion (classDRow9Design a) (translatedType.window (classDRow9Design a)) N0 center
      (translatedDesignM01Polynomial (classDRow9Design a) (classDRow9_covers a ha hb) N0)
      (translatedType.rootValue (classDRow9Design a) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow9Design a) (classDRow9_covers a ha hb)
    N0 center e he hDecay hNV

#print axioms classDRow9_covers
#print axioms classDRow9_contentC
#print axioms classDRow9_kernel_to_m01
end CatalanCore.Uniform.ClassD
