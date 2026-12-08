module

public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeM01

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

/-- Class D row 2, the third-shift translated-arm descriptor. -/
def classDRow2ThirdDesign : TranslatedArmDesign :=
  chiThreeShiftPi2Over9Arm (1/3)

/-- Class D row 2, the two-thirds-shift translated-arm descriptor. -/
def classDRow2TwoThirdsDesign : TranslatedArmDesign :=
  chiThreeShiftPi2Over9Arm (2/3)

theorem classDRow2Third_covers : classDRow2ThirdDesign.Covers := by decide +kernel

theorem classDRow2TwoThirds_covers : classDRow2TwoThirdsDesign.Covers := by decide +kernel


/-- Row-2 CS12 conclusion conditional on its explicitly supplied kernel check. -/
theorem classDRow2Third_kernel_to_m01 (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow2ThirdDesign)
      (translatedType.template classDRow2ThirdDesign.compile) (translatedType.window classDRow2ThirdDesign)=some e)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow2ThirdDesign) N0 center
        (translatedDesignM01Polynomial classDRow2ThirdDesign classDRow2Third_covers N0))
      (armScale classDRow2ThirdDesign) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow2ThirdDesign) N0 center
        (translatedDesignM01Polynomial classDRow2ThirdDesign classDRow2Third_covers N0))
      (armScale classDRow2ThirdDesign) mu a b) :
    TranslatedM01Conclusion classDRow2ThirdDesign (translatedType.window classDRow2ThirdDesign) N0 center
      (translatedDesignM01Polynomial classDRow2ThirdDesign classDRow2Third_covers N0)
      (translatedType.rootValue classDRow2ThirdDesign e).eval Decay rho mu a b := by
  exact translated_design_kernel_to_m01 translatedType classDRow2ThirdDesign classDRow2Third_covers N0 center e he hDecay hNV

/-- Row-2 CS12 conclusion conditional on its explicitly supplied kernel check. -/
theorem classDRow2TwoThirds_kernel_to_m01 (N0 : ℕ) (center : ℝ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow2TwoThirdsDesign)
      (translatedType.template classDRow2TwoThirdsDesign.compile) (translatedType.window classDRow2TwoThirdsDesign)=some e)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow2TwoThirdsDesign) N0 center
        (translatedDesignM01Polynomial classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0))
      (armScale classDRow2TwoThirdsDesign) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow2TwoThirdsDesign) N0 center
        (translatedDesignM01Polynomial classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0))
      (armScale classDRow2TwoThirdsDesign) mu a b) :
    TranslatedM01Conclusion classDRow2TwoThirdsDesign (translatedType.window classDRow2TwoThirdsDesign) N0 center
      (translatedDesignM01Polynomial classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0)
      (translatedType.rootValue classDRow2TwoThirdsDesign e).eval Decay rho mu a b := by
  exact translated_design_kernel_to_m01 translatedType classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0 center e he hDecay hNV

#print axioms classDRow2Third_covers
#print axioms classDRow2TwoThirds_covers
#print axioms classDRow2Third_kernel_to_m01
#print axioms classDRow2TwoThirds_kernel_to_m01

end CatalanCore.Uniform.ClassD
