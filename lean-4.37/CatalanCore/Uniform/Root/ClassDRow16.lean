module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow16Design  : TranslatedArmDesign := zeta2TranslatedArm

theorem classDRow16_covers  : classDRow16Design.Covers := by
  decide +kernel

theorem classDRow16_contentC  (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow16Design)
      (translatedType.template classDRow16Design.compile)
      (translatedType.window classDRow16Design)=some e) :
    ((translatedType.rootValue classDRow16Design e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation classDRow16Design
        (armScale classDRow16Design k))
        (primeWindow (translatedType.window classDRow16Design)⁻¹ (armScale classDRow16Design k))
        0 (armScale classDRow16Design k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC classDRow16Design classDRow16_covers he

theorem classDRow16_kernel_to_m01  (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow16Design)
      (translatedType.template classDRow16Design.compile)
      (translatedType.window classDRow16Design)=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow16Design) N0 center
        (translatedDesignM01Polynomial classDRow16Design classDRow16_covers N0))
      (armScale classDRow16Design) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow16Design) N0 center
        (translatedDesignM01Polynomial classDRow16Design classDRow16_covers N0))
      (armScale classDRow16Design) mu lo hi) :
    TranslatedM01Conclusion classDRow16Design (translatedType.window classDRow16Design) N0 center
      (translatedDesignM01Polynomial classDRow16Design classDRow16_covers N0)
      (translatedType.rootValue classDRow16Design e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType classDRow16Design classDRow16_covers
    N0 center e he hDecay hNV

#print axioms classDRow16_covers
#print axioms classDRow16_contentC
#print axioms classDRow16_kernel_to_m01
end CatalanCore.Uniform.ClassD
