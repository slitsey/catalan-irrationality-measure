module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow17Design  : TranslatedArmDesign := zeta3TranslatedArm

theorem classDRow17_covers  : classDRow17Design.Covers := by
  decide +kernel

theorem classDRow17_contentC  (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow17Design)
      (translatedType.template classDRow17Design.compile)
      (translatedType.window classDRow17Design)=some e) :
    ((translatedType.rootValue classDRow17Design e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation classDRow17Design
        (armScale classDRow17Design k))
        (primeWindow (translatedType.window classDRow17Design)⁻¹ (armScale classDRow17Design k))
        0 (armScale classDRow17Design k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC classDRow17Design classDRow17_covers he

theorem classDRow17_kernel_to_m01  (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow17Design)
      (translatedType.template classDRow17Design.compile)
      (translatedType.window classDRow17Design)=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow17Design) N0 center
        (translatedDesignM01Polynomial classDRow17Design classDRow17_covers N0))
      (armScale classDRow17Design) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow17Design) N0 center
        (translatedDesignM01Polynomial classDRow17Design classDRow17_covers N0))
      (armScale classDRow17Design) mu lo hi) :
    TranslatedM01Conclusion classDRow17Design (translatedType.window classDRow17Design) N0 center
      (translatedDesignM01Polynomial classDRow17Design classDRow17_covers N0)
      (translatedType.rootValue classDRow17Design e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType classDRow17Design classDRow17_covers
    N0 center e he hDecay hNV

#print axioms classDRow17_covers
#print axioms classDRow17_contentC
#print axioms classDRow17_kernel_to_m01
end CatalanCore.Uniform.ClassD
