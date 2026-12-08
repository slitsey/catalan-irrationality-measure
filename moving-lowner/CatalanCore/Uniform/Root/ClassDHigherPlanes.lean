module
public import CatalanCore.Uniform.Root.ClassDPlaneUniformContent
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDNamedCentre
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
public import CatalanCore.Uniform.Bank.Plane1.Frame
public import Mathlib.NumberTheory.ZetaValues
import all CatalanCore.Uniform.Root.ClassDPlaneUniformContent
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.Content.Generic.UR
open Filter HOL CatalanCore.Uniform.ClassD CatalanCore.Uniform.Decay.Class

/-- The content certificate of one design gives the measure at any design with the same content. -/
theorem measure_of_equal_content (D E : TranslatedArmDesign) (hD : D.Covers) (hE : E.Covers)
    (lattice : ArmCarrierLattice D)
    (degree_ge : 2 ≤ (armRationalCarrier D hD lattice).effectiveStepDegree)
    (degree_le : (armRationalCarrier D hD lattice).effectiveStepDegree / 2 ≤ D.depth)
    {e : ClosedExpr}
    (he : classIntegrateC (translatedType.conductor E)
      (translatedType.template E.compile) (translatedType.window E) = some e)
    (hValue : translatedPlaneTemplateValue translatedType.template D =
      translatedPlaneTemplateValue translatedType.template E)
    {decay rho mu x : ℝ} {c : ℚ}
    (hDecay : HasScaledDecayD (classDPositiveFamily (armClassDCarrier D hD lattice))
      (armClassDCarrier D hD lattice).nativeScale 2 decay rho)
    (hc : c ≠ 0)
    (hCentre : (armClassDCarrier D hD lattice).centre = (c : ℝ) * x)
    (hGap : 0 < decay + e.eval) (hRho : 0 < rho) (hMu : rho / (decay + e.eval) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-mu) < |x - (p : ℝ) / q| := by
  have hn := classIntegrateC_success (translatedType.conductor D) (translatedType.template D.compile)
    (translatedType.window D) (translatedType.tail_ok D hD)
  cases h : classIntegrateC (translatedType.conductor D) (translatedType.template D.compile)
      (translatedType.window D) with
  | none => exact False.elim (hn h)
  | some ed =>
    have hEq : ed.eval = e.eval := (uniformCarrierValue D hD ed h).symm.trans
      (hValue.trans (uniformCarrierValue E hE e he))
    have hRoot : (translatedType.rootValue D ed).eval = e.eval := by
      rw [ConstructionType.rootValue_eval]
      have hz (p : ℕ) : translatedType.specialRate D p = 0 := rfl
      simp only [hz, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      exact hEq
    exact translated_design_measure_at_named_centre D hD lattice degree_ge degree_le h hDecay hc
      hCentre (by rw [hRoot]; exact hGap) hRho (by rw [hRoot]; exact hMu)
end CatalanCore.Uniform.Content.Generic.UR

namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

theorem tsum_zeta_three : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) = (riemannZeta 3).re := by
  symm
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have ec : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rfl
  rw [ec] at h
  have hz : riemannZeta 3 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by simpa using h
  rw [hz, Complex.ofReal_re, hs.tsum_eq_zero_add]
  simp

theorem plane2_centre (T : ℚ) (hT : T ≠ 0) :
    (plane2HigherCarrier T).centre = -2 * (riemannZeta 3).re - (T : ℝ) * Real.pi ^ 2 / 3 := by
  rw [armClassDCarrier_centre_series, plane2Terms T hT]
  have hhalf : (∑' k : ℕ, 1 / ((k : ℝ) + (1/2 : ℚ)) ^ 2) = Real.pi ^ 2 / 2 :=
    CatalanCore.Uniform.Bank.Plane1.hurwitz_half_pi
  have hone : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
    simpa only [hurwitzTail2, Rat.cast_one] using CatalanCore.Uniform.Bank.Plane1.hurwitz_one_pi
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat, Nat.cast_one, Rat.cast_one, Rat.cast_neg, one_mul]
  rw [hhalf, hone, tsum_zeta_three]
  ring

theorem plane3_centre (T : ℚ) :
    (plane3HigherCarrier T).centre = -2 * (T : ℝ) * (riemannZeta 3).re + Real.pi ^ 4 / 15 := by
  have h4 : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 4) = Real.pi ^ 4 / 90 := by
    calc
      _ = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 := by
        simpa using hasSum_zeta_four.summable.tsum_eq_zero_add.symm
      _ = _ := hasSum_zeta_four.tsum_eq
  rw [armClassDCarrier_centre_series, plane3Terms T]
  by_cases h : T = 0
  · subst h
    simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num only [Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero, Nat.cast_ofNat]
    rw [h4]
    ring
  · simp only [h, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num only [Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg, Nat.cast_ofNat]
    rw [tsum_zeta_three, h4]
    ring

#print axioms plane2_centre
#print axioms plane3_centre
end CatalanCore.Uniform.ClassD
