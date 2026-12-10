module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow1Design  : TranslatedArmDesign := chi3PureTranslatedArm

theorem classDRow1_covers  : classDRow1Design.Covers := by
  decide +kernel

theorem classDRow1_contentC  (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow1Design)
      (translatedType.template classDRow1Design.compile)
      (translatedType.window classDRow1Design)=some e) :
    ((translatedType.rootValue classDRow1Design e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation classDRow1Design
        (armScale classDRow1Design k))
        (primeWindow (translatedType.window classDRow1Design)⁻¹ (armScale classDRow1Design k))
        0 (armScale classDRow1Design k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC classDRow1Design classDRow1_covers he

theorem classDRow1_kernel_to_m01  (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow1Design)
      (translatedType.template classDRow1Design.compile)
      (translatedType.window classDRow1Design)=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow1Design) N0 center
        (translatedDesignM01Polynomial classDRow1Design classDRow1_covers N0))
      (armScale classDRow1Design) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow1Design) N0 center
        (translatedDesignM01Polynomial classDRow1Design classDRow1_covers N0))
      (armScale classDRow1Design) mu lo hi) :
    TranslatedM01Conclusion classDRow1Design (translatedType.window classDRow1Design) N0 center
      (translatedDesignM01Polynomial classDRow1Design classDRow1_covers N0)
      (translatedType.rootValue classDRow1Design e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType classDRow1Design classDRow1_covers
    N0 center e he hDecay hNV

#print axioms classDRow1_covers
#print axioms classDRow1_contentC
#print axioms classDRow1_kernel_to_m01
end CatalanCore.Uniform.ClassD
