module
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow19Design (slope : ℚ) : TranslatedArmDesign := zeta3Pi4PlaneArm slope

theorem classDRow19_covers (slope : ℚ) : (classDRow19Design slope).Covers :=
  plane3Higher_covers slope

theorem classDRow19_contentC (slope : ℚ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow19Design slope))
      (translatedType.template (classDRow19Design slope).compile)
      (translatedType.window (classDRow19Design slope))=some e) :
    ((translatedType.rootValue (classDRow19Design slope) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (classDRow19Design slope)
        (armScale (classDRow19Design slope) k))
        (primeWindow (translatedType.window (classDRow19Design slope))⁻¹ (armScale (classDRow19Design slope) k))
        0 (armScale (classDRow19Design slope) k)) Filter.atTop := by
  rw [ConstructionType.rootValue_eval]
  simpa only [translatedLaw] using translatedType.root_contentC (classDRow19Design slope) (classDRow19_covers slope) he

theorem classDRow19_kernel_to_m01 (slope : ℚ) (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow19Design slope))
      (translatedType.template (classDRow19Design slope).compile)
      (translatedType.window (classDRow19Design slope))=some e)
    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale (classDRow19Design slope)) N0 center
        (translatedDesignM01Polynomial (classDRow19Design slope) (classDRow19_covers slope) N0))
      (armScale (classDRow19Design slope)) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale (classDRow19Design slope)) N0 center
        (translatedDesignM01Polynomial (classDRow19Design slope) (classDRow19_covers slope) N0))
      (armScale (classDRow19Design slope)) mu lo hi) :
    TranslatedM01Conclusion (classDRow19Design slope) (translatedType.window (classDRow19Design slope)) N0 center
      (translatedDesignM01Polynomial (classDRow19Design slope) (classDRow19_covers slope) N0)
      (translatedType.rootValue (classDRow19Design slope) e).eval Decay rho mu lo hi := by
  exact translated_design_kernel_to_m01 translatedType (classDRow19Design slope) (classDRow19_covers slope)
    N0 center e he hDecay hNV

#print axioms classDRow19_covers
#print axioms classDRow19_contentC
#print axioms classDRow19_kernel_to_m01
end CatalanCore.Uniform.ClassD
