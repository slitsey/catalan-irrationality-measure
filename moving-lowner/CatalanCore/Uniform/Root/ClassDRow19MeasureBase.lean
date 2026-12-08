module
public import CatalanCore.Uniform.Root.ClassDRow19
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDNamedCentre
public import Mathlib.NumberTheory.ZetaValues
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

theorem classDRow19_named_centre :
    (plane3HigherCarrier 1).centre = -2 * (riemannZeta 3).re + Real.pi ^ 4 / 15 := by
  rw [armClassDCarrier_centre_series]
  have ht : (zeta3Pi4PlaneArm 1).collectedTerms = [(1,2,-1),(1,3,2)] := by
    simpa using plane3Terms 1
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
  have h4 : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 4) = Real.pi ^ 4 / 90 := by
    calc
      _ = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 := by
        simpa using hasSum_zeta_four.summable.tsum_eq_zero_add.symm
      _ = _ := hasSum_zeta_four.tsum_eq
  rw [ht]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num only [Rat.cast_ofNat,Rat.cast_neg,Nat.cast_ofNat]
  rw [h3,h4]
  ring

/- The kernel value enters only as the hypothesis `he`; the numeric gap and
   exponent are the hypotheses `hGap`, `hMu`. Slope 1. -/
theorem classDRow19_measure_of_kernel (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (classDRow19Design 1))
      (translatedType.template (classDRow19Design 1).compile)
      (translatedType.window (classDRow19Design 1)) = some e)
    {decay rho mu : ℝ}
    (hDecay : HasScaledDecayD (classDPositiveFamily (plane3HigherCarrier 1))
      (plane3HigherCarrier 1).nativeScale 2 decay rho)
    (hGap : 0 < decay + (translatedType.rootValue (classDRow19Design 1) e).eval)
    (hRho : 0 < rho)
    (hMu : rho / (decay + (translatedType.rootValue (classDRow19Design 1) e).eval) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |((riemannZeta 3).re - Real.pi ^ 4 / 30) - (p : ℝ) / q| := by
  refine translated_design_measure_at_named_centre (classDRow19Design 1)
    (plane3Higher_covers 1) (plane3Higher_lattice 1)
    (by change 2 ≤ (armRationalCarrier (zeta3Pi4PlaneArm 1) _ _).effectiveStepDegree
        rw [plane3Higher_degree]; norm_num)
    (by change (armRationalCarrier (zeta3Pi4PlaneArm 1) _ _).effectiveStepDegree / 2 ≤
          (zeta3Pi4PlaneArm 1).depth
        rw [plane3Higher_degree]; norm_num [zeta3Pi4PlaneArm])
    he hDecay (c := -2) (by norm_num) ?_ hGap hRho hMu
  have h2 : (((-2 : ℚ)) : ℝ) = -2 := by norm_num
  rw [h2]
  exact classDRow19_named_centre.trans (by ring)

#print axioms classDRow19_named_centre
#print axioms classDRow19_measure_of_kernel
end CatalanCore.Uniform.ClassD
