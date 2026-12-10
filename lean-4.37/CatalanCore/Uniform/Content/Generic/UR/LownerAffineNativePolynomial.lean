module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmAffineDesign
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureNativeBase

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- The variables of the recentered pencil have different roles: the first
changes the weights, and the second is the diagonal unknown. -/
inductive ArmAffineVariable
  | parameter
  | unknown
  deriving DecidableEq

private def affineBasisWeight (linear : Bool) (c : ℚ × ℚ) : ℚ :=
  if linear then c.2 else c.1

private def affineBasisTerms (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (linear : Bool) : List (ℚ × ℕ × ℚ) :=
  A.collectedTerms.map fun (s, h, c) =>
    (s + (armModeMoveAt M n s : ℚ), h, affineBasisWeight linear c)

private def affineBasisOffset (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (linear : Bool) : ℚ :=
  (A.collectedTerms.map fun (s, h, c) =>
    (h : ℚ) * affineBasisWeight linear c *
      ((List.range (armModeMoveAt M n s)).map fun j =>
        ((s + (j : ℚ)) ^ (h + 1))⁻¹).sum).sum

private noncomputable def affineBasisFrame (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (linear : Bool) : CauchyFrame ℚ :=
  frameOfCell (RatData.ofTerms (affineBasisTerms A M n linear))
    (-affineBasisOffset A M n linear) n (armModeSuffixAt M n) deleted

/-- The actual pencil is affine in its source weights and in the free common
diagonal, so its determinant is a polynomial in the two independent variables. -/
noncomputable def armAffineNativePolynomial (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) :
    MvPolynomial ArmAffineVariable ℚ :=
  let B := affineBasisFrame A M n deleted false
  let C := affineBasisFrame A M n deleted true
  (Matrix.of fun i j : Fin B.n =>
    MvPolynomial.C (B.lowner i j) +
      MvPolynomial.X .parameter * MvPolynomial.C (C.lowner i j) +
      (if B.xs i = B.ys j then MvPolynomial.X .unknown else 0)).det

/-- The coefficientwise bulk valuation minimizes over both the weight
parameter and the diagonal unknown. -/
noncomputable def armAffineNativeValuation (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] :
    WithTop ℤ :=
  c47MvGauss p (armAffineNativePolynomial A M n deleted)

private theorem affine_list_sum {α : Type} (xs : List α)
    (f g : α → ℚ) (T : ℚ) :
    (xs.map fun x => f x + T * g x).sum =
      (xs.map f).sum + T * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem native_r_affine (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (n k : ℕ) :
    (RatData.ofTerms (armModeTermsAt (A.specialize T) M n) : RatData ℚ).r k =
      (RatData.ofTerms (affineBasisTerms A M n false) : RatData ℚ).r k +
        T * (RatData.ofTerms (affineBasisTerms A M n true) : RatData ℚ).r k := by
  simp only [RatData.r, RatData.ofTerms, armModeTermsAt, A.collectedTerms_specialize T hT,
    affineBasisTerms, affineBasisWeight, Bool.false_eq_true, ite_false, ite_true, List.map_map,
    Polynomial.eval_zero, add_zero, Rat.cast_id]
  rw [← affine_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_def]
  ring

private theorem native_dr_affine (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (n k : ℕ) :
    (RatData.ofTerms (armModeTermsAt (A.specialize T) M n) : RatData ℚ).dr k =
      (RatData.ofTerms (affineBasisTerms A M n false) : RatData ℚ).dr k +
        T * (RatData.ofTerms (affineBasisTerms A M n true) : RatData ℚ).dr k := by
  simp only [RatData.dr, RatData.ofTerms, armModeTermsAt, A.collectedTerms_specialize T hT,
    affineBasisTerms, affineBasisWeight, Bool.false_eq_true, ite_false, ite_true, List.map_map,
    Polynomial.derivative_zero, Polynomial.eval_zero, add_zero, Rat.cast_id]
  rw [← affine_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_def]
  ring

private theorem native_offset_affine (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (n : ℕ) :
    armModeOffsetAt (A.specialize T) M n =
      affineBasisOffset A M n false + T * affineBasisOffset A M n true := by
  simp only [armModeOffsetAt, A.collectedTerms_specialize T hT,
    affineBasisOffset, affineBasisWeight, Bool.false_eq_true, ite_false, ite_true, List.map_map]
  rw [← affine_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_def]
  ring

private theorem native_lowner_affine (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (n : ℕ) (I : List ℕ)
    (i j : Fin (affineBasisFrame A M n I false).n) :
    (armNativeFrame (A.specialize T) M n I (0 : ℚ)).lowner i j =
      (affineBasisFrame A M n I false).lowner i j +
        T * (affineBasisFrame A M n I true).lowner i j := by
  let B := affineBasisFrame A M n I false
  let C := affineBasisFrame A M n I true
  let G := armNativeFrame (A.specialize T) M n I (0 : ℚ)
  have hf (t : ℤ) : G.f t = B.f t + T * C.f t := by
    simp only [G, B, C, armNativeFrame, affineBasisFrame, frameOfCell, CauchyFrame.ofRat,
      RatData.f, native_r_affine A T hT, Finset.sum_add_distrib, Finset.mul_sum]
  have hd (t : ℤ) : G.d t = B.d t + T * C.d t := by
    simp only [G, B, C, armNativeFrame, affineBasisFrame, frameOfCell, CauchyFrame.ofRat,
      RatData.diag, RatData.dsum, mul_one, sub_zero, zero_sub,
      native_dr_affine A T hT, native_offset_affine A T hT, Finset.sum_add_distrib,
      ← Finset.mul_sum, Rat.cast_id]
    ring
  change G.lowner i j = B.lowner i j + T * C.lowner i j
  by_cases h : B.xs i = B.ys j
  · have hG : G.xs i = G.ys j := h
    have hC : C.xs i = C.ys j := h
    rw [G.lowner_apply_diag _ _ hG, B.lowner_apply_diag _ _ h, C.lowner_apply_diag _ _ hC, hd]
    rfl
  · have hG : G.xs i ≠ G.ys j := h
    have hC : C.xs i ≠ C.ys j := h
    rw [G.lowner_apply_ne _ _ hG, B.lowner_apply_ne _ _ h, C.lowner_apply_ne _ _ hC, hf, hf]
    change (((B.ys j - B.xs i : ℤ) : ℚ))⁻¹ *
      ((B.f (B.ys j) + T * C.f (B.ys j)) - (B.f (B.xs i) + T * C.f (B.xs i))) =
      _ + T * ((((B.ys j - B.xs i : ℤ) : ℚ))⁻¹ * (C.f (B.ys j) - C.f (B.xs i)))
    ring

noncomputable def armAffineBind (T : ℚ) : ArmAffineVariable → MvPolynomial Unit ℚ
  | .parameter => MvPolynomial.C T
  | .unknown => MvPolynomial.X ()

/-- Specializing the polynomial parameter changes only the source weights.
The free diagonal variable is retained. -/
theorem armAffineNativePolynomial_specialize (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (n : ℕ) (I : List ℕ) :
    MvPolynomial.aeval (armAffineBind T) (armAffineNativePolynomial A M n I) =
      armMemberFormal (A.specialize T) M n I := by
  unfold armAffineNativePolynomial armMemberFormal
  rw [AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  let B := affineBasisFrame A M n I false
  let C := affineBasisFrame A M n I true
  let G := armNativeFrame (A.specialize T) M n I (0 : ℚ)
  change MvPolynomial.aeval (armAffineBind T)
    (MvPolynomial.C (B.lowner i j) + MvPolynomial.X .parameter * MvPolynomial.C (C.lowner i j) +
      (if B.xs i = B.ys j then MvPolynomial.X .unknown else 0)) =
      MvPolynomial.C (G.lowner i j) +
      (if B.xs i = B.ys j then MvPolynomial.X () else 0)
  rw [native_lowner_affine A T hT M n I]
  by_cases h : B.xs i = B.ys j <;> simp [h, armAffineBind, map_add, map_mul] <;> rfl

/-- At an integral parameter the coefficientwise bulk bound survives
specialization to the actual native Gauss determinant. -/
theorem armAffineNativeValuation_le_specialize (A : TranslatedArmAffineDesign)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (n : ℕ) (I : List ℕ)
    (p : ℕ) [Fact p.Prime]
    (hIntegral : CatalanCore.Content.GV p 0 (MvPolynomial.C T : MvPolynomial Unit ℚ)) :
    armAffineNativeValuation A M n I p ≤ armNativeValuation (A.specialize T) M n I p := by
  have hX : CatalanCore.Content.GV p 0 (MvPolynomial.X () : MvPolynomial Unit ℚ) :=
    CatalanCore.Content.GV.var ()
  have hg : ∀ i, CatalanCore.Content.GV p 0 (armAffineBind T i) := by
    rintro (_ | _) <;> assumption
  have h := c47MvGauss_bind₁_le p (armAffineNativePolynomial A M n I) (armAffineBind T) hg
  change c47MvGauss p (armAffineNativePolynomial A M n I) ≤
    c47MvGauss p (MvPolynomial.aeval (armAffineBind T) (armAffineNativePolynomial A M n I)) at h
  rw [armAffineNativePolynomial_specialize A T hT] at h
  rw [armNativeValuation, dite_eq_left (Fact.out : p.Prime),
    ← arm_member_formal_eval (A.specialize T) M n I (betaGaussX p), arm_gauss_aeval]
  exact h

#print axioms armAffineNativePolynomial_specialize
#print axioms armAffineNativeValuation_le_specialize

end CatalanCore.Uniform.Content.Generic.UR
