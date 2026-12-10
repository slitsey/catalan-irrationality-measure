module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineNativePolynomial
public import CatalanCore.Uniform.Content.Generic.UR.GaussField
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineNativePolynomial

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GaussField

section Field
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

/-- The actual translated data with an affine coefficient, over the field of
the two formal variables. The shifts and alternating nodes are unchanged. -/
noncomputable def armAffineNativeData (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (T : K) : RatData K :=
  ⟨A.collectedTerms.map fun (s, h, c) =>
    ⟨((s + (armModeMoveAt M n s : ℚ) : ℚ) : K), h, (c.1 : K) + T * (c.2 : K)⟩, 0⟩

noncomputable def armAffineNativeOffset (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (T : K) : K :=
  algebraMap ℚ K (affineBasisOffset A M n false) +
    T * algebraMap ℚ K (affineBasisOffset A M n true)

noncomputable def armAffineNativeFrameAt (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (T X : K) : CauchyFrame K :=
  frameOfCell (armAffineNativeData A M n T) (X - armAffineNativeOffset A M n T)
    n (armModeSuffixAt M n) deleted

private theorem affine_sum {α : Type*} (xs : List α) (T : K) (f g : α → K) :
    (xs.map fun u => f u + T * g u).sum = (xs.map f).sum + T * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem armAffineNativeOffset_eq_sum (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (T : K) :
    armAffineNativeOffset A M n T =
      (A.collectedTerms.map fun (s, h, c) =>
        (h : K) * ((c.1 : K) + T * (c.2 : K)) *
          ((List.range (armModeMoveAt M n s)).map fun j : ℕ =>
            (((s : K) + (j : K)) ^ (h + 1))⁻¹).sum).sum := by
  simp only [armAffineNativeOffset, affineBasisOffset, affineBasisWeight,
    Bool.false_eq_true, ite_false, ite_true, map_list_sum, List.map_map]
  rw [← affine_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have hrat (q : ℚ) : algebraMap ℚ K q = (q : K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, map_mul, map_list_sum,
    List.map_map, Function.comp_def, map_natCast, map_inv₀, map_pow, map_add]
  simp only [hrat]
  ring

private theorem native_field_r (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n k : ℕ) (T : K) :
    (armAffineNativeData A M n T).r k =
      algebraMap ℚ K ((RatData.ofTerms (affineBasisTerms A M n false)).r (k : ℚ)) +
        T * algebraMap ℚ K ((RatData.ofTerms (affineBasisTerms A M n true)).r (k : ℚ)) := by
  simp only [armAffineNativeData, RatData.r, RatData.ofTerms, affineBasisTerms, affineBasisWeight,
    Bool.false_eq_true, ite_false, ite_true, List.map_map, Polynomial.eval_zero, add_zero, map_list_sum]
  rw [← affine_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul, map_inv₀, map_pow, map_add, map_natCast, map_ratCast]
  ring

private theorem native_field_dr (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n k : ℕ) (T : K) :
    (armAffineNativeData A M n T).dr k =
      algebraMap ℚ K ((RatData.ofTerms (affineBasisTerms A M n false)).dr (k : ℚ)) +
        T * algebraMap ℚ K ((RatData.ofTerms (affineBasisTerms A M n true)).dr (k : ℚ)) := by
  simp only [armAffineNativeData, RatData.dr, RatData.ofTerms, affineBasisTerms, affineBasisWeight,
    Bool.false_eq_true, ite_false, ite_true, List.map_map, Polynomial.derivative_zero,
    Polynomial.eval_zero, add_zero, map_list_sum]
  rw [← affine_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul, map_inv₀, map_pow, map_add, map_neg, map_natCast, map_ratCast]
  ring

private theorem native_field_lowner (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (I : List ℕ) (T X : K) (i j : Fin (affineBasisFrame A M n I false).n) :
    let B := affineBasisFrame A M n I false
    let C := affineBasisFrame A M n I true
    (armAffineNativeFrameAt A M n I T X).lowner i j =
      algebraMap ℚ K (B.lowner i j) + T * algebraMap ℚ K (C.lowner i j) +
        (if B.xs i = B.ys j then X else 0) := by
  let B := affineBasisFrame A M n I false
  let C := affineBasisFrame A M n I true
  let G := armAffineNativeFrameAt A M n I T X
  have hf (t : ℤ) : G.f t = algebraMap ℚ K (B.f t) + T * algebraMap ℚ K (C.f t) := by
    simp only [G, B, C, armAffineNativeFrameAt, affineBasisFrame, frameOfCell, CauchyFrame.ofRat,
      RatData.f, map_sum, native_field_r, Finset.sum_add_distrib, Finset.mul_sum]
  have hd (t : ℤ) : G.d t = algebraMap ℚ K (B.d t) + T * algebraMap ℚ K (C.d t) + X := by
    simp only [G, B, C, armAffineNativeFrameAt, affineBasisFrame, frameOfCell, CauchyFrame.ofRat,
      RatData.diag, RatData.dsum, mul_one, sub_zero, armAffineNativeOffset,
      map_sum, map_add, map_neg, native_field_dr, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  change G.lowner i j = algebraMap ℚ K (B.lowner i j) + T * algebraMap ℚ K (C.lowner i j) +
    (if B.xs i = B.ys j then X else 0)
  by_cases h : B.xs i = B.ys j
  · have hG : G.xs i = G.ys j := h
    have hC : C.xs i = C.ys j := h
    rw [G.lowner_apply_diag _ _ hG, B.lowner_apply_diag _ _ h, C.lowner_apply_diag _ _ hC,
      ite_eq_left h, hd]
    rfl
  · have hG : G.xs i ≠ G.ys j := h
    have hC : C.xs i ≠ C.ys j := h
    rw [G.lowner_apply_ne _ _ hG, B.lowner_apply_ne _ _ h, C.lowner_apply_ne _ _ hC,
      ite_eq_right h, add_zero, hf, hf]
    simp only [map_mul, map_inv₀, map_sub, map_intCast]
    have hCX : C.xs i = B.xs i := rfl
    have hCY : C.ys j = B.ys j := rfl
    rw [hCX, hCY]
    change (((B.ys j - B.xs i : ℤ) : K))⁻¹ *
      ((algebraMap ℚ K (B.f (B.ys j)) + T * algebraMap ℚ K (C.f (B.ys j))) -
        (algebraMap ℚ K (B.f (B.xs i)) + T * algebraMap ℚ K (C.f (B.xs i)))) = _
    ring

theorem armAffineNativePolynomial_eval (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (I : List ℕ) (T X : K) :
    MvPolynomial.aeval (fun v : ArmAffineVariable => match v with
      | .parameter => T
      | .unknown => X) (armAffineNativePolynomial A M n I) =
        (armAffineNativeFrameAt A M n I T X).lowner.det := by
  unfold armAffineNativePolynomial
  rw [AlgHom.map_det]
  let B := affineBasisFrame A M n I false
  let C := affineBasisFrame A M n I true
  congr 1
  ext i j
  rw [native_field_lowner]
  change MvPolynomial.aeval (fun v : ArmAffineVariable => match v with
    | .parameter => T
    | .unknown => X) (MvPolynomial.C (B.lowner i j) +
      MvPolynomial.X .parameter * MvPolynomial.C (C.lowner i j) +
      (if B.xs i = B.ys j then MvPolynomial.X .unknown else 0)) =
    algebraMap ℚ K (B.lowner i j) + T * algebraMap ℚ K (C.lowner i j) +
      (if B.xs i = B.ys j then X else 0)
  by_cases h : B.xs i = B.ys j <;> simp [h, map_add, map_mul]

end Field

noncomputable def armAffineGaussVariable (p : ℕ) [Fact p.Prime] (v : ArmAffineVariable) :
    GaussK p ArmAffineVariable :=
  algebraMap (MvPolynomial ArmAffineVariable ℚ_[p]) (GaussK p ArmAffineVariable) (MvPolynomial.X v)

private theorem affine_gauss_aeval (p : ℕ) [Fact p.Prime] (P : MvPolynomial ArmAffineVariable ℚ) :
    gaussVal p ArmAffineVariable (MvPolynomial.aeval (armAffineGaussVariable p) P) =
      c47MvGauss p P := by
  let i := algebraMap (MvPolynomial ArmAffineVariable ℚ_[p]) (GaussK p ArmAffineVariable)
  let f := MvPolynomial.map (σ := ArmAffineVariable) (algebraMap ℚ ℚ_[p])
  let ev : MvPolynomial ArmAffineVariable ℚ →ₐ[ℚ] GaussK p ArmAffineVariable :=
    MvPolynomial.aeval (armAffineGaussVariable p)
  have hMap : i.comp f = ev.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      change i (f (MvPolynomial.C q)) = ev (MvPolynomial.C q)
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq]
      exact ((IsScalarTower.algebraMap_apply ℚ ℚ_[p] (GaussK p ArmAffineVariable) q).trans
        (IsScalarTower.algebraMap_apply ℚ_[p] (MvPolynomial ArmAffineVariable ℚ_[p])
          (GaussK p ArmAffineVariable) (algebraMap ℚ ℚ_[p] q))).symm
    · intro v
      change i (f (MvPolynomial.X v)) = ev (MvPolynomial.X v)
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
      rfl
  have h := congrArg (fun g : MvPolynomial ArmAffineVariable ℚ →+* GaussK p ArmAffineVariable => g P) hMap
  change i (f P) = ev P at h
  change gaussVal p ArmAffineVariable (ev P) = _
  rw [← h]
  exact Valuation.extendToLocalization_apply_map_apply (gaussValA p ArmAffineVariable)
    (gaussValA_supp p ArmAffineVariable) (GaussK p ArmAffineVariable) (f P)

/-- The coefficientwise valuation is exactly that of the affine Cauchy
frame over the two-variable local Gauss field. -/
theorem armAffineNativeValuation_eq_frame (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (n : ℕ) (I : List ℕ) (p : ℕ) [Fact p.Prime] :
    armAffineNativeValuation A M n I p =
      gaussVal p ArmAffineVariable
        (armAffineNativeFrameAt A M n I
          (armAffineGaussVariable p .parameter) (armAffineGaussVariable p .unknown)).lowner.det := by
  have hVars : (fun v : ArmAffineVariable => match v with
      | .parameter => armAffineGaussVariable p .parameter
      | .unknown => armAffineGaussVariable p .unknown) = armAffineGaussVariable p := by
    funext v
    cases v <;> rfl
  have hEval := armAffineNativePolynomial_eval A M n I
    (armAffineGaussVariable p .parameter) (armAffineGaussVariable p .unknown)
  rw [hVars] at hEval
  rw [armAffineNativeValuation, ← affine_gauss_aeval, hEval]

#print axioms armAffineNativePolynomial_eval
#print axioms armAffineNativeValuation_eq_frame

end CatalanCore.Uniform.Content.Generic.UR
