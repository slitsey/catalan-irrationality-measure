module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeMeasure
public import CatalanCore.Measure.TiedNV
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.Content.Generic.UR
open Filter HOL CatalanCore.Uniform.ClassD CatalanCore.Uniform.Decay.Class
theorem translated_design_measure_at_named_centre (D : TranslatedArmDesign) (hD : D.Covers)
    (lattice : ArmCarrierLattice D)
    (degree_ge : 2 ≤ (armRationalCarrier D hD lattice).effectiveStepDegree)
    (degree_le : (armRationalCarrier D hD lattice).effectiveStepDegree / 2 ≤ D.depth)
    {e : ClosedExpr}
    (he : classIntegrateC (translatedType.conductor D)
      (translatedType.template D.compile) (translatedType.window D) = some e)
    {decay rho mu x : ℝ} {c : ℚ}
    (hDecay : HasScaledDecayD (classDPositiveFamily (armClassDCarrier D hD lattice))
      (armClassDCarrier D hD lattice).nativeScale 2 decay rho)
    (hc : c ≠ 0)
    (hCentre : (armClassDCarrier D hD lattice).centre = (c : ℝ) * x)
    (hGap : 0 < decay + (translatedType.rootValue D e).eval)
    (hRho : 0 < rho)
    (hMu : rho / (decay + (translatedType.rootValue D e).eval) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |x - (p : ℝ) / q|
 := by
  obtain ⟨mu',hMu',hMu''⟩ := exists_between hMu
  have h := translated_design_measure D hD lattice degree_ge degree_le
    he hDecay hGap hRho hMu'
  rw [hCentre] at h
  exact CatalanCore.Measure.plain_measure_smul hc hMu'' h

#print axioms translated_design_measure_at_named_centre
end CatalanCore.Uniform.Content.Generic.UR
