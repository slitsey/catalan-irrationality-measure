module
public import CatalanCore.Uniform.Root.ClassDRow18
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDNamedCentre
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
public import CatalanCore.Uniform.Bank.Plane1.Frame
public import Mathlib.NumberTheory.ZetaValues
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
import all CatalanCore.Uniform.Root.ClassDRow18
import all CatalanCore.Frame.Spec
import all CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

theorem classDRow18_named_centre :
    (plane2HigherCarrier 1).centre = -2 * ((riemannZeta 3).re + Real.pi ^ 2 / 6) := by
  rw [armClassDCarrier_centre_series]
  have ht : (zeta3Pi2PlaneArm 1).collectedTerms = [(1/2,1,-1),(1,1,1),(1,2,-1)] :=
    plane2Terms 1 (by norm_num)
  have h3 : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) = (riemannZeta 3).re :=
    by
      symm
      have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
      have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
        Real.summable_one_div_nat_pow.2 (by norm_num)
      have ec : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 =
          ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun n => ?_
        push_cast
        rfl
      rw [ec] at h
      have hz : riemannZeta 3 =
          ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by simpa using h
      rw [hz,Complex.ofReal_re,hs.tsum_eq_zero_add]
      simp
  have hhalf : (∑' k : ℕ, 1 / ((k : ℝ) + (1/2 : ℚ)) ^ 2) = Real.pi ^ 2 / 2 :=
    CatalanCore.Uniform.Bank.Plane1.hurwitz_half_pi
  have hone : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 :=
    by simpa only [hurwitzTail2,Rat.cast_one] using CatalanCore.Uniform.Bank.Plane1.hurwitz_one_pi
  rw [ht]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.cast_ofNat,Rat.cast_one,Rat.cast_neg,one_mul]
  rw [hhalf,hone,h3]
  ring

/- The peer's actual kernel equality and its numeric lower bound remain
   explicit until the typed scheduler's representative certificate lands. -/
theorem classDRow18_measure_of_kernel (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor classDRow18Design)
      (translatedType.template classDRow18Design.compile)
      (translatedType.window classDRow18Design) = some e)
    (hValue : (-(3340245769065075670709369388368557852079593554531266449152354289 /
      919163973045583482439029441996780321784749821696053457203056000) : ℝ) ≤
      (translatedType.rootValue classDRow18Design e).eval)
    (hDecay : HasScaledDecayD (classDPositiveFamily (plane2HigherCarrier 1))
      (plane2HigherCarrier 1).nativeScale 2
      (3.683006) (7.34852)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(149.965 : ℝ)) < |((riemannZeta 3).re + Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  have hGap : 0 < (3.683006 : ℝ) +
      (translatedType.rootValue classDRow18Design e).eval := by
    linarith
  refine translated_design_measure_at_named_centre classDRow18Design
    (plane2Higher_covers 1) (plane2Higher_lattice 1)
    (by change 2 ≤ (armRationalCarrier (zeta3Pi2PlaneArm 1) _ _).effectiveStepDegree
        rw [plane2Higher_degree]; norm_num)
    (by change (armRationalCarrier (zeta3Pi2PlaneArm 1) _ _).effectiveStepDegree / 2 ≤
          (zeta3Pi2PlaneArm 1).depth
        rw [plane2Higher_degree]; norm_num [zeta3Pi2PlaneArm])
    he hDecay (c := -2) (by norm_num) ?_ hGap (by norm_num) ?_
  · simpa only [classDRow18Design,plane2HigherCarrier,Rat.cast_neg,Rat.cast_ofNat] using
      classDRow18_named_centre
  · apply (div_lt_iff₀ hGap).mpr
    linarith


#print axioms classDRow18_named_centre
#print axioms classDRow18_measure_of_kernel
end CatalanCore.Uniform.ClassD

