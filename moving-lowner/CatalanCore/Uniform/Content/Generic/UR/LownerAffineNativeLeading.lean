module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineGaussBulk
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeDigits
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGaussFrame

public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private def affinePoleOrder (derivative : Bool) : ℕ :=
  if derivative then 2 else 1

private def affinePoleWeight (derivative : Bool) (c : ℚ) : ℚ :=
  if derivative then -c else c

/-- The two rational coefficients of the leading prefix, at every actual
node including those omitted by the window selector. -/
def armAffineLeadingPrefix (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (p n : ℕ) (t : ℤ) (linear derivative : Bool) : ℚ :=
  let e := affinePoleOrder derivative
  ∑ j ∈ range t.toNat, (A.collectedTerms.map fun a =>
    lownerLambdaLeadingTerm p (j + armModeMoveAt M n a.1) e e a.1
      (affinePoleWeight derivative (if linear then a.2.2.2 else a.2.2.1))).sum

section Valuation

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
  {v : AddValuation K (WithTop ℤ)}

private theorem affineLeadingTerm_two_coeff {p i e : ℕ} (hp : p.Prime)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1) (he : 0 < e)
    (s c₀ c₁ : ℚ) (hc₀ : 0 ≤ v (c₀ : K)) (hc₁ : 0 ≤ v (c₁ : K))
    (hs : ¬ p ∣ s.den) (hsmall : ((s.den : ℤ) * (i : ℤ) + s.num).natAbs < p ^ 2)
    (T : K) (hT : 0 ≤ v T) :
    1 ≤ v ((p : K) ^ e * (((c₀ : K) + T * (c₁ : K)) * (((i : K) + (s : K)) ^ e)⁻¹) -
      ((lownerLambdaLeadingTerm p i e e s c₀ : K) +
        T * (lownerLambdaLeadingTerm p i e e s c₁ : K))) := by
  let B : K := (((i : K) + (s : K)) ^ e)⁻¹
  let a : K := (p : K) ^ e * ((c₀ : K) * B) - (lownerLambdaLeadingTerm p i e e s c₀ : K)
  let b : K := (p : K) ^ e * ((c₁ : K) * B) - (lownerLambdaLeadingTerm p i e e s c₁ : K)
  have ha : 1 ≤ v a := lownerLambda_arm_first_digit hp hpv hP he s c₀ hc₀ hs hsmall (fun _ => le_rfl)
  have hb : 1 ≤ v b := lownerLambda_arm_first_digit hp hpv hP he s c₁ hc₁ hs hsmall (fun _ => le_rfl)
  have hTb : 1 ≤ v (T * b) := by
    rw [AddValuation.map_mul]
    exact hb.trans (le_add_of_nonneg_left hT)
  have hr :
      (p : K) ^ e * (((c₀ : K) + T * (c₁ : K)) * B) -
        ((lownerLambdaLeadingTerm p i e e s c₀ : K) +
          T * (lownerLambdaLeadingTerm p i e e s c₁ : K)) = a + T * b := by
    dsimp only [a, b]
    ring
  change 1 ≤ v ((p : K) ^ e * (((c₀ : K) + T * (c₁ : K)) * B) - _)
  rw [hr]
  exact (le_min ha hTb).trans (v.map_add _ _)

private noncomputable def affineLeadingRaw (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (t : ℤ) (T : K) (derivative : Bool) : K :=
  let e := affinePoleOrder derivative
  ∑ j ∈ range t.toNat, (A.collectedTerms.map fun a =>
    ((affinePoleWeight derivative a.2.2.1 : K) + T * (affinePoleWeight derivative a.2.2.2 : K)) *
      ((((j + armModeMoveAt M n a.1 : ℕ) : K) + (a.1 : K)) ^ e)⁻¹).sum

private theorem affineLeadingRaw_digit (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    {p n : ℕ} (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (t : ℤ) (T : K) (hT : 0 ≤ v T) (derivative : Bool)
    (hCoeff : ∀ a ∈ A.collectedTerms, 0 ≤ v (a.2.2.1 : K) ∧ 0 ≤ v (a.2.2.2 : K))
    (hDen : ∀ a ∈ A.collectedTerms, ¬ p ∣ a.1.den)
    (hHeight : ∀ a ∈ A.collectedTerms, ∀ j < t.toNat,
      ((a.1.den : ℤ) * ((j + armModeMoveAt M n a.1 : ℕ) : ℤ) + a.1.num).natAbs < p ^ 2) :
    1 ≤ v ((p : K) ^ affinePoleOrder derivative * affineLeadingRaw A M n t T derivative -
      ((armAffineLeadingPrefix A M p n t false derivative : K) +
        T * (armAffineLeadingPrefix A M p n t true derivative : K))) := by
  let e := affinePoleOrder derivative
  have he : 0 < e := by cases derivative <;> decide
  simp only [affineLeadingRaw, armAffineLeadingPrefix, Bool.false_eq_true, ite_false, ite_true,
    Rat.cast_sum, Rat.cast_list_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply v.map_le_sum
  intro j hj
  rw [← List.sum_map_mul_left]
  simp only [List.map_map, Function.comp_apply]
  rw [← affine_sum]
  apply armDigit_list_difference
  intro a ha
  have hWeight (c : ℚ) (hc : 0 ≤ v (c : K)) : 0 ≤ v (affinePoleWeight derivative c : K) := by
    cases derivative with
    | false => exact hc
    | true => simpa only [affinePoleWeight, ite_true, Rat.cast_neg, AddValuation.map_neg] using hc
  exact affineLeadingTerm_two_coeff hp hpv hP he _ _ _
    (hWeight _ (hCoeff a ha).1) (hWeight _ (hCoeff a ha).2) (hDen a ha)
    (hHeight a ha j (Finset.mem_range.mp hj)) T hT

private theorem affine_raw_value (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (n : ℕ) (t : ℤ) (deleted : List ℕ) (T X : K) :
    (armAffineNativeFrameAt A M n deleted T X).f t = affineLeadingRaw A M n t T false := by
  change (∑ j ∈ range t.toNat, (armAffineNativeData A M n T).r (j : K)) = _
  unfold affineLeadingRaw
  apply Finset.sum_congr rfl
  intro j _
  simp only [armAffineNativeData, RatData.r, List.map_map, Polynomial.eval_zero, add_zero,
    affinePoleWeight, affinePoleOrder, Bool.false_eq_true, ite_false]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hOrd := (hA.2.2.2.1 a ha).2.2
  simp only [Function.comp_apply, hOrd, Rat.cast_add, Rat.cast_natCast, Nat.cast_add]
  congr 2
  ac_rfl

private theorem affine_raw_diagonal (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (n : ℕ) (t : ℤ) (deleted : List ℕ) (T X : K) :
    (armAffineNativeFrameAt A M n deleted T X).d t =
      (X - armAffineNativeOffset A M n T) + affineLeadingRaw A M n t T true := by
  simp only [armAffineNativeFrameAt, frameOfCell, CauchyFrame.ofRat, RatData.diag,
    RatData.dsum, mul_one, sub_zero]
  congr 1
  unfold affineLeadingRaw
  apply Finset.sum_congr rfl
  intro j _
  simp only [armAffineNativeData, RatData.dr, List.map_map, Polynomial.derivative_zero,
    Polynomial.eval_zero, add_zero, affinePoleWeight, affinePoleOrder, ite_true]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hOrd := (hA.2.2.2.1 a ha).2.2
  simp only [Function.comp_apply, hOrd, Nat.cast_one, one_mul, Rat.cast_add, Rat.cast_neg,
    Rat.cast_natCast, Nat.cast_add]
  rw [show (j : K) + ((a.1 : K) + (armModeMoveAt M n a.1 : K)) =
    (j : K) + (armModeMoveAt M n a.1 : K) + (a.1 : K) by ac_rfl]
  ring

/-- Normalized native affine value and derivative have the exact coefficientwise
leading digits. The diagonal uses the integral recentered probe in the interior. -/
theorem armAffineNative_leading_digits (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) {p n : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (t : ℤ) (deleted : List ℕ) (T X : K) (hT : 0 ≤ v T)
    (hCentre : 0 ≤ v (X - armAffineNativeOffset A M n T))
    (hCoeff : ∀ a ∈ A.collectedTerms, 0 ≤ v (a.2.2.1 : K) ∧ 0 ≤ v (a.2.2.2 : K))
    (hDen : ∀ a ∈ A.collectedTerms, ¬ p ∣ a.1.den)
    (hHeight : ∀ a ∈ A.collectedTerms, ∀ j < t.toNat,
      ((a.1.den : ℤ) * ((j + armModeMoveAt M n a.1 : ℕ) : ℤ) + a.1.num).natAbs < p ^ 2) :
    let F := armAffineNativeFrameAt A M n deleted T X
    let V := fun b => (armAffineLeadingPrefix A M p n t false b : K) +
      T * (armAffineLeadingPrefix A M p n t true b : K)
    (1 ≤ v ((p : K) * F.f t - V false)) ∧ (1 ≤ v ((p : K) ^ 2 * F.d t - V true)) := by
  dsimp only
  constructor
  · rw [affine_raw_value A hA]
    simpa only [affinePoleOrder, Bool.false_eq_true, ite_false, pow_one] using
      affineLeadingRaw_digit A M hp hpv hP t T hT false hCoeff hDen hHeight
  · rw [affine_raw_diagonal A hA, mul_add, add_sub_assoc]
    have hc : (1 : WithTop ℤ) ≤ v ((p : K) ^ 2 * (X - armAffineNativeOffset A M n T)) := by
      rw [AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
      exact (by decide : (1 : WithTop ℤ) ≤ ((2 : ℕ) : WithTop ℤ)).trans
        (le_add_of_nonneg_right hCentre)
    have hd := affineLeadingRaw_digit A M hp hpv hP t T hT true hCoeff hDen hHeight
    simp only [affinePoleOrder, ite_true] at hd
    exact (le_min hc hd).trans (v.map_add _ _)

end Valuation

#print axioms armAffineNative_leading_digits

end CatalanCore.Uniform.Content.Generic.UR
