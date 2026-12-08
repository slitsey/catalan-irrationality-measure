module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

/-- LOWNER-LEAN-SPEC row 18, the opened Plane II descriptor at T=1.
Reuse the exact stored literal: terms [(1/2,1,-1),(1,1,1),(1,2,-1)],
suffix 247/3456, unit move 425/6858, stride 815086, depth 1. -/
def classDRow18Design : TranslatedArmDesign := zeta3Pi2PlaneArm 1

theorem classDRow18_covers : classDRow18Design.Covers := by decide +kernel

/-- The literal is exactly the recorded opened geometry, not an older regression control. -/
theorem classDRow18_literal : classDRow18Design =
    { terms := [(1/2,1,-1),(1,1,1),(1,2,-1)]
      modes := [⟨247/3456,[(1,425/6858)]⟩]
      stride := 815086
      depth := 1 } := rfl

/-- The content conclusion uses the same explicit, not-yet-run kernel equality. -/
theorem classDRow18_contentC (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow18Design)
      (translatedType.template classDRow18Design.compile)
      (translatedType.window classDRow18Design)=some e) :
    ((translatedType.rootValue classDRow18Design e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation classDRow18Design
        (armScale classDRow18Design k))
        (primeWindow (translatedType.window classDRow18Design)⁻¹ (armScale classDRow18Design k))
        0 (armScale classDRow18Design k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC classDRow18Design classDRow18_covers he

/-- The priced kernel equality remains an explicit input. No root value is evaluated here. -/
theorem classDRow18_kernel_to_m01 (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow18Design)
      (translatedType.template classDRow18Design.compile)
      (translatedType.window classDRow18Design)=some e)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow18Design) N0 center
        (translatedDesignM01Polynomial classDRow18Design classDRow18_covers N0))
      (armScale classDRow18Design) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow18Design) N0 center
        (translatedDesignM01Polynomial classDRow18Design classDRow18_covers N0))
      (armScale classDRow18Design) mu a b) :
    TranslatedM01Conclusion classDRow18Design (translatedType.window classDRow18Design) N0 center
      (translatedDesignM01Polynomial classDRow18Design classDRow18_covers N0)
      (translatedType.rootValue classDRow18Design e).eval Decay rho mu a b :=
  translated_design_kernel_to_m01 translatedType classDRow18Design classDRow18_covers
    N0 center e he hDecay hNV

#print axioms classDRow18_covers
#print axioms classDRow18_literal
#print axioms classDRow18_contentC
#print axioms classDRow18_kernel_to_m01
end CatalanCore.Uniform.ClassD
