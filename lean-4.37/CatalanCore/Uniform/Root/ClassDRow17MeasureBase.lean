module
public import CatalanCore.Uniform.Root.ClassDRow17
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDNamedCentre
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
public import Mathlib.NumberTheory.ZetaValues
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

theorem classDRow17_named_centre :
    zeta3HigherCarrier.centre = -2 * (riemannZeta 3).re := by
  rw [armClassDCarrier_centre_series]
  have ht : zeta3TranslatedArm.collectedTerms = [(1,2,-1)] := by
    norm_num [zeta3TranslatedArm, TranslatedArmDesign.collectedTerms,
      TranslatedArmDesign.toCauchy, CauchyScheme.netCoeff, List.eraseDups_cons]
  have h3 : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) = (riemannZeta 3).re := by
    symm
    have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have e : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 =
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      push_cast
      rfl
    have hz : riemannZeta 3 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      rw [e] at h
      simpa using h
    rw [hz,Complex.ofReal_re,hs.tsum_eq_zero_add]
    simp
  rw [ht]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,Nat.cast_ofNat]
  rw [h3]
  ring

/- The kernel value enters only as the hypothesis `he`; the numeric gap and
   exponent are the hypotheses `hGap`, `hMu`. -/
theorem classDRow17_measure_of_kernel (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow17Design)
      (translatedType.template classDRow17Design.compile)
      (translatedType.window classDRow17Design) = some e)
    {decay rho mu : ℝ}
    (hDecay : HasScaledDecayD (classDPositiveFamily zeta3HigherCarrier)
      zeta3HigherCarrier.nativeScale 2 decay rho)
    (hGap : 0 < decay + (translatedType.rootValue classDRow17Design e).eval)
    (hRho : 0 < rho)
    (hMu : rho / (decay + (translatedType.rootValue classDRow17Design e).eval) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |(riemannZeta 3).re - (p : ℝ) / q| := by
  refine translated_design_measure_at_named_centre classDRow17Design
    zeta3Higher_covers zeta3Higher_lattice
    (by change 2 ≤ (armRationalCarrier zeta3TranslatedArm _ _).effectiveStepDegree
        exact zeta3Higher_degree.ge)
    (by change (armRationalCarrier zeta3TranslatedArm _ _).effectiveStepDegree / 2 ≤
          zeta3TranslatedArm.depth
        rw [zeta3Higher_degree]; norm_num [zeta3TranslatedArm])
    he hDecay (c := -2) (by norm_num) ?_ hGap hRho hMu
  have h2 : (((-2 : ℚ)) : ℝ) = -2 := by norm_num
  rw [h2]
  exact classDRow17_named_centre

#print axioms classDRow17_named_centre
#print axioms classDRow17_measure_of_kernel
end CatalanCore.Uniform.ClassD
