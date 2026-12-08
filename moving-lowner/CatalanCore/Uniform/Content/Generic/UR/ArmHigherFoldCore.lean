module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedData
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherGExprC15Assignment
public import CatalanCore.Uniform.Content.Generic.UR.ArmFoldedNativeRead
public import CatalanCore.Uniform.NV.Antidifference
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-! Native order-two fold. The scalar branch concerns unit-only support and
undisplaced half arms. Displaced half arms use the separate formula pivot.
The determinant estimate is not yet proved; the declarations below establish
only the arithmetic of the fixed weight forms and even-period relabelling. -/

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL Matrix
/-- Explicit uniform rounding/deletion debit for the scalar order-two fold.
The period factor bounds the physical and augmented ranges on x > s/9. -/
def armHigherFoldDebit (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  1048576 * (D.depth + 13) *
    (33 + ⌈9 * (1 + armModeRankMove M 1) / armModeRankSuffix M⌉₊) ^ 2

/-- The concrete principal prefix followed by paired alternating periods. -/
def armHigherFoldShape (M : TranslatedArmMode) (x : ℚ) : ArmHigherPivotShape :=
  ⟨.folded, ⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1,
    2 * (⌊(2 * armModeRankSuffix M) / x⌋₊ / 2), 0⟩
/-- Moving a label by an even number of whole periods preserves its residue. -/
private theorem foldEvenResidue (t p q : ℕ) :
    (t + 2 * q * p) % p = t % p := by
  simp [Nat.add_mod, Nat.mul_mod]

/-- The same move preserves the alternating row/column orientation. -/
private theorem foldEvenParity (t p q : ℕ) :
    (t + 2 * q * p) % 2 = t % 2 := by
  simp [Nat.add_mod, Nat.mul_mod]

/-- Any translated half cut determined by the residue survives the move. -/
private theorem foldEvenHalf (t p q cut : ℕ) :
    ((t + 2 * q * p) % p < cut) ↔ (t % p < cut) := by
  rw [foldEvenResidue]

private theorem foldMinTranslate (a b c : ℝ) :
    a + min b c = min (a + b) (a + c) := by
  rcases le_total b c with h | h
  · have hh : a + b ≤ a + c := by linarith
    rw [min_eq_left h, min_eq_left hh]
  · have hh : a + c ≤ a + b := by linarith
    rw [min_eq_right h, min_eq_right hh]

/-- The unit-only branch is precisely the two fixed weight forms. -/
theorem armHigherFoldUnitForms (m₀ m₁ m₂ m₃ : ℝ) :
    min (2 * (m₀ + m₁)) (2 * (m₂ + m₃)) =
      min (2 * m₀ + 2 * m₁) (2 * m₂ + 2 * m₃) := by
  congr 1 <;> ring

/-- The mixed branch is the five prescribed forms, with no potential search.
The order of the first two and the next two forms is immaterial. -/
theorem armHigherFoldMixedForms (m₀ m₁ m₂ m₃ : ℝ) :
    min (2 * (m₀ + m₁) + min m₂ m₃)
      (min (2 * (m₂ + m₃) + min m₀ m₁) (m₀ + m₁ + m₂ + m₃)) =
    min (2 * m₀ + 2 * m₁ + m₂)
      (min (2 * m₀ + 2 * m₁ + m₃)
        (min (m₀ + 2 * m₂ + 2 * m₃)
          (min (m₁ + 2 * m₂ + 2 * m₃) (m₀ + m₁ + m₂ + m₃)))) := by
  have h₀ : 2 * (m₀ + m₁) = 2 * m₀ + 2 * m₁ := by ring
  have h₁ : 2 * (m₂ + m₃) + m₀ = m₀ + 2 * m₂ + 2 * m₃ := by ring
  have h₂ : 2 * (m₂ + m₃) + m₁ = m₁ + 2 * m₂ + 2 * m₃ := by ring
  simp only [foldMinTranslate, h₀, h₁, h₂, min_assoc]


/- The following is the fixed four-cell table in Paper II, Theorem rows2(iii).
It is arithmetic used after the native Schur-entry estimates, not a substitute
for those estimates. Cells 0/1 form one period and cells 2/3 the next. -/

def armHigherFoldCellCharge (mixed : Bool) (i j : Fin 4) : ℕ :=
  if i.val / 2 = j.val / 2 then
    if mixed = true ∧ i ≠ j then 1 else 0
  else 2

def armHigherFoldUnitWeight (q : Fin 2) (i : Fin 4) : ℕ :=
  if i.val / 2 = q.val then 2 else 0

def armHigherFoldMixedWeight (q : Fin 5) : Fin 4 → ℕ :=
  match q.val with
  | 0 => ![2, 2, 0, 1]
  | 1 => ![2, 2, 1, 0]
  | 2 => ![0, 1, 2, 2]
  | 3 => ![1, 0, 2, 2]
  | _ => ![1, 1, 1, 1]

def armHigherFoldMixedAnchor (q : Fin 5) : ℕ :=
  if q.val < 2 then 1 else 0

/-- Both unit-only weight forms cover the four-cell table. -/
theorem armHigherFoldUnitWeight_cover (q : Fin 2) (i j : Fin 4) :
    armHigherFoldCellCharge false i j ≤ armHigherFoldUnitWeight q i + armHigherFoldUnitWeight q j := by
  fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [armHigherFoldCellCharge, armHigherFoldUnitWeight]

/-- Each of the five mixed forms separately covers the four-cell table. -/
theorem armHigherFoldMixedWeight_cover (q : Fin 5) (i j : Fin 4) :
    armHigherFoldCellCharge true i j ≤ armHigherFoldMixedWeight q i + armHigherFoldMixedWeight q j := by
  fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [armHigherFoldCellCharge, armHigherFoldMixedWeight]

/-- An off-E label in the low-weight period can be charged one in the unit case. -/
theorem armHigherFoldUnitAnchor_cover (q : Fin 2) (a i : Fin 4)
    (ha : a.val / 2 ≠ q.val) :
    armHigherFoldCellCharge false a i ≤ 1 + armHigherFoldUnitWeight q i := by
  fin_cases q <;> fin_cases a <;> fin_cases i <;>
    norm_num [armHigherFoldCellCharge, armHigherFoldUnitWeight] at *

/-- The selected anchor period charges an off-E label one in the mixed case. -/
theorem armHigherFoldMixedAnchor_cover (q : Fin 5) (a i : Fin 4)
    (ha : a.val / 2 = armHigherFoldMixedAnchor q) :
    armHigherFoldCellCharge true a i ≤ 1 + armHigherFoldMixedWeight q i := by
  fin_cases q <;> fin_cases a <;> fin_cases i <;>
    norm_num [armHigherFoldCellCharge, armHigherFoldMixedWeight, armHigherFoldMixedAnchor] at *


/- A concrete admission step. The highest-order unit prefix is a nonzero
multiple of the second harmonic prefix. Consecutive rational interpolation of
that prefix is rigid by the existing isolated-pole antidifference theorem. -/

private def foldHarmonic (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, 1 / ((j : ℚ) + 1) ^ 2

private theorem foldHarmonic_step (κ i : ℕ) :
    (((Polynomial.X + Polynomial.C ((κ : ℚ) + 1)) ^ 2 : Polynomial ℚ).eval (i : ℚ)) *
      (foldHarmonic (κ + (i + 1)) - foldHarmonic (κ + i)) = 1 := by
  have hne : ((κ + i : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have he : (i : ℚ) + ((κ : ℚ) + 1) = ((κ + i : ℕ) : ℚ) + 1 := by
    push_cast
    ring
  simp only [foldHarmonic, Nat.add_succ, Finset.sum_range_succ,
    add_sub_cancel_left, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, he]
  exact mul_div_cancel₀ 1 (pow_ne_zero 2 hne)

private theorem foldHarmonicPole (κ : ℕ) :
    CatalanCore.Uniform.NV.IsolatedStepPole (1 : ℚ) (-((κ : ℚ) + 1))
      ((Polynomial.X + Polynomial.C ((κ : ℚ) + 1)) ^ 2) (1 : Polynomial ℚ) := by
  refine ⟨by norm_num, by simp, by simp, ?_, ?_⟩
  · intro n
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    apply pow_ne_zero
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    linarith
  · intro n
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    apply pow_ne_zero
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    linarith

/-- Values at 2m consecutive nodes exclude a rational interpolant whose
numerator and denominator both have degree below m. This is the precise
characteristic-zero obstruction used for the alternating pivot. -/
private theorem foldHarmonic_no_pair (κ m : ℕ) (hm : 0 < m)
    (P Q : Polynomial ℚ) (hP : P.natDegree ≤ m - 1) (hQ : Q.natDegree ≤ m - 1)
    (hint : ∀ i < 2 * m, Q.eval (i : ℚ) = foldHarmonic (κ + i) * P.eval (i : ℚ)) :
    P = 0 := by
  classical
  let D : Polynomial ℚ := (Polynomial.X + Polynomial.C ((κ : ℚ) + 1)) ^ 2
  let E := CatalanCore.Uniform.NV.stepDefect (1 : ℚ) D 1 Q P
  have hEdeg : E.natDegree ≤ 2 * (m - 1) + 2 - 2 :=
    CatalanCore.Uniform.NV.natDegree_stepDefect_le 1 D 1 Q P 2 (m - 1)
      (by omega) (by
        change ((Polynomial.X + Polynomial.C ((κ : ℚ) + 1)) ^ 2 : Polynomial ℚ).natDegree ≤ 2
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C]) (by simp) hQ hP
  have hE : E = 0 := by
    apply CatalanCore.Rect.CharZeroNV.eq_zero_of_hermite_roots
      (CatalanCore.Uniform.NV.fieldNodes (Finset.range (2 * m - 1))) ∅ (by simp) E
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i < 2 * m - 1 := Finset.mem_range.mp hi
      apply CatalanCore.Uniform.NV.stepDefect_eval_zero 1 D 1 Q P (i : ℚ)
        (foldHarmonic (κ + i)) (foldHarmonic (κ + (i + 1)))
      · exact hint i (by omega)
      · simpa only [Nat.cast_add, Nat.cast_one] using hint (i + 1) (by omega)
      · simpa only [D, Polynomial.eval_one] using foldHarmonic_step κ i
    · simp
    · rw [CatalanCore.Uniform.NV.card_fieldNodes, Finset.card_range, Finset.card_empty, add_zero]
      omega
  by_contra hP0
  have hne := (foldHarmonicPole κ).nonsummable Q P hP0
  exact hne hE


private noncomputable def foldOddNodes (m : ℕ) : Finset ℚ :=
  (Finset.range m).image (fun j : ℕ => ((2 * j + 1 : ℕ) : ℚ))

private theorem foldOddNodes_card (m : ℕ) : (foldOddNodes m).card = m := by
  classical
  unfold foldOddNodes
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  change ((2 * a + 1 : ℕ) : ℚ) = ((2 * b + 1 : ℕ) : ℚ) at h
  have he : 2 * a + 1 = 2 * b + 1 := Nat.cast_injective h
  omega

private def foldHarmonicField (κ : ℕ) (x : ℚ) : ℚ :=
  foldHarmonic (κ + ⌊x⌋₊)

/-- The actual divided-difference kernel on the alternating harmonic block
is zero. Barycentric numerators supply the polynomial pair; its vanishing is
proved above rather than assumed as a condition on the design. -/
private theorem foldHarmonicKernel_weights (κ m : ℕ) (hm : 0 < m) (w : ℚ → ℚ)
    (hk : ∀ j < m, CatalanCore.Rect.CharZeroNV.loewnerRow (foldOddNodes m)
      (foldHarmonicField κ) (fun _ => 0) w ((2 * j : ℕ) : ℚ) = 0) :
    ∀ a ∈ foldOddNodes m, w a = 0 := by
  classical
  let B := foldOddNodes m
  let f := foldHarmonicField κ
  let P := CatalanCore.Arith.Hybrid.FiniteFieldCorank.numerator B w
  let Q := CatalanCore.Arith.Hybrid.FiniteFieldCorank.numerator B (fun b => w b * f b)
  have hf (i : ℕ) : f (i : ℚ) = foldHarmonic (κ + i) := by
    simp [f, foldHarmonicField]
  have hcard : B.card = m := foldOddNodes_card m
  have hP : P.natDegree ≤ m - 1 := by
    simpa only [hcard] using
      CatalanCore.Arith.Hybrid.FiniteFieldCorank.natDegree_numerator_le B w
  have hQ : Q.natDegree ≤ m - 1 := by
    simpa only [hcard] using
      CatalanCore.Arith.Hybrid.FiniteFieldCorank.natDegree_numerator_le B (fun b => w b * f b)
  have hPzero : P = 0 := by
    apply foldHarmonic_no_pair κ m hm P Q hP hQ
    intro i hi
    by_cases heven : i % 2 = 0
    · have he : i = 2 * (i / 2) := by omega
      have hn : (i : ℚ) ∉ B := by
        intro hin
        obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hin
        have hji : 2 * j + 1 = i := by exact_mod_cast hjEq
        omega
      have heQ : ((2 * (i / 2) : ℕ) : ℚ) = (i : ℚ) := by exact_mod_cast he.symm
      have hk' : CatalanCore.Rect.CharZeroNV.loewnerRow B f (fun _ => 0) w (i : ℚ) = 0 := by
        simpa only [heQ] using hk (i / 2) (by omega)
      have hv := CatalanCore.Rect.CharZeroNV.kernel_value_outside B f (fun _ => 0) w
        (i : ℚ) hn hk'
      simpa only [hf] using hv
    · have he : i = 2 * (i / 2) + 1 := by omega
      have hin : (i : ℚ) ∈ B := by
        refine Finset.mem_image.mpr ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
        exact_mod_cast he.symm
      have hv := CatalanCore.Rect.CharZeroNV.kernel_value_inside B f w (i : ℚ) hin
      simpa only [hf] using hv
  exact CatalanCore.Rect.CharZeroNV.numerator_zero_implies_weights B w hPzero


/-- The alternating block, indexed by its odd nodes; subtracting one from
its row index selects the preceding even node. -/
private noncomputable def foldHarmonicMatrix (κ m : ℕ) :
    Matrix (foldOddNodes m) (foldOddNodes m) ℚ :=
  fun a b => CatalanCore.Uniform.NV.loewnerEntry (foldHarmonicField κ)
    (fun _ => 0) (a.val - 1) b.val

private theorem foldHarmonicMatrix_row (κ m : ℕ) (v : foldOddNodes m → ℚ)
    (a : foldOddNodes m) :
    CatalanCore.Rect.CharZeroNV.loewnerRow (foldOddNodes m) (foldHarmonicField κ)
      (fun _ => 0) (CatalanCore.Uniform.NV.weights (foldOddNodes m) v) (a.val - 1) =
      (foldHarmonicMatrix κ m *ᵥ v) a := by
  classical
  calc
    _ = ∑ b : foldOddNodes m,
        CatalanCore.Uniform.NV.loewnerEntry (foldHarmonicField κ) (fun _ => 0)
          (a.val - 1) b.val * CatalanCore.Uniform.NV.weights (foldOddNodes m) v b.val :=
      (Finset.sum_coe_sort (foldOddNodes m) (fun b : ℚ =>
        CatalanCore.Uniform.NV.loewnerEntry (foldHarmonicField κ) (fun _ => 0)
          (a.val - 1) b * CatalanCore.Uniform.NV.weights (foldOddNodes m) v b)).symm
    _ = _ := by
      simp only [CatalanCore.Uniform.NV.weights_mem, foldHarmonicMatrix,
        Matrix.mulVec, dotProduct]

/-- The concrete second-harmonic alternating divided-difference block has
nonzero rational determinant, including the empty block. -/
private theorem foldHarmonicMatrix_det_ne (κ m : ℕ) :
    (foldHarmonicMatrix κ m).det ≠ 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    have he : foldOddNodes 0 = ∅ := by simp [foldOddNodes]
    haveI : IsEmpty (foldOddNodes 0) := by rw [he]; infer_instance
    simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let A := foldHarmonicMatrix κ m
  have hker (v : foldOddNodes m → ℚ) (hv : A *ᵥ v = 0) : v = 0 := by
    have hw := foldHarmonicKernel_weights κ m hmpos
      (CatalanCore.Uniform.NV.weights (foldOddNodes m) v) (by
        intro j hj
        have ha : ((2 * j + 1 : ℕ) : ℚ) ∈ foldOddNodes m :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        let a : foldOddNodes m := ⟨((2 * j + 1 : ℕ) : ℚ), ha⟩
        have hnode : a.val - 1 = ((2 * j : ℕ) : ℚ) := by
          dsimp [a]
          push_cast
          ring
        have hr := foldHarmonicMatrix_row κ m v a
        rw [hnode] at hr
        rw [hr]
        exact congrFun hv a)
    funext a
    change v a = 0
    simpa only [CatalanCore.Uniform.NV.weights_mem] using hw a.val a.property
  have hi : Function.Injective A.mulVec := by
    intro v w he
    have hz : A *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
    exact sub_eq_zero.mp (hker (v - w) hz)
  exact (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi) |>.ne_zero

#print axioms foldEvenResidue
#print axioms foldEvenParity
#print axioms armHigherFoldMixedForms
#print axioms armHigherFoldMixedWeight_cover
#print axioms armHigherFoldMixedAnchor_cover
#print axioms foldHarmonic_no_pair
#print axioms foldHarmonicKernel_weights
#print axioms foldHarmonicMatrix_det_ne

/-- A constant nonsingular alternating tail makes the principal Gauss-probe
pencil nonsingular. This is admission algebra using Mathlib's block determinant,
not a second native elimination or valuation theorem. -/
private theorem foldProbeBlock_det_ne {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ]
    (A : Matrix ι ι ℚ) (B : Matrix ι τ ℚ) (C : Matrix τ ι ℚ) (D : Matrix τ τ ℚ)
    (hD : D.det ≠ 0) :
    (Matrix.fromBlocks
      (Matrix.scalar ι (Polynomial.X : Polynomial ℚ) + A.map Polynomial.C)
      (B.map Polynomial.C) (C.map Polynomial.C) (D.map Polynomial.C)).det ≠ 0 := by
  classical
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have hpoly : IsUnit (D.map (Polynomial.C : ℚ →+* Polynomial ℚ)).det := by
    change IsUnit ((Polynomial.C : ℚ →+* Polynomial ℚ).mapMatrix D).det
    rw [← RingHom.map_det]
    exact hu.map Polynomial.C
  letI := Matrix.invertibleOfIsUnitDet (D.map (Polynomial.C : ℚ →+* Polynomial ℚ)) hpoly
  have hleft : (D⁻¹).map (Polynomial.C : ℚ →+* Polynomial ℚ) * D.map Polynomial.C = 1 := by
    change (Polynomial.C.mapMatrix D⁻¹) * (Polynomial.C.mapMatrix D) = 1
    rw [← map_mul, Matrix.nonsing_inv_mul D hu, map_one]
  have hinv : ⅟(D.map (Polynomial.C : ℚ →+* Polynomial ℚ)) = (D⁻¹).map Polynomial.C :=
    invOf_eq_left_inv hleft
  let S : Matrix ι ι ℚ := B * D⁻¹ * C - A
  have hmap : (B * D⁻¹ * C).map (Polynomial.C : ℚ →+* Polynomial ℚ) =
      B.map Polynomial.C * (D⁻¹).map Polynomial.C * C.map Polynomial.C := by
    rw [Matrix.map_mul, Matrix.map_mul]
  have hschur :
      Matrix.scalar ι (Polynomial.X : Polynomial ℚ) + A.map Polynomial.C -
        B.map Polynomial.C * ⅟(D.map Polynomial.C) * C.map Polynomial.C =
          Matrix.charmatrix S := by
    rw [hinv, ← hmap]
    ext i j
    simp only [Matrix.charmatrix, S, Matrix.sub_apply, Matrix.add_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, map_sub]
    abel
  rw [Matrix.det_fromBlocks₂₂, hschur]
  apply mul_ne_zero
  · exact hpoly.ne_zero
  · exact (Matrix.charpoly_monic S).ne_zero

#print axioms foldProbeBlock_det_ne


private theorem foldShiftResidue (t p k : ℕ) (h : 2 * k * p ≤ t) :
    (t - 2 * k * p) % p = t % p := by
  have hd := Nat.sub_add_cancel h
  simpa only [hd] using (foldEvenResidue (t - 2 * k * p) p k).symm

private theorem foldShiftParity (t p k : ℕ) (h : 2 * k * p ≤ t) :
    (t - 2 * k * p) % 2 = t % 2 := by
  have hd := Nat.sub_add_cancel h
  simpa only [hd] using (foldEvenParity (t - 2 * k * p) p k).symm

/-- A formula bound for every physical principal period and the even fold tail.
This is the period factor used in the computable constant debit. -/
private theorem foldPeriods_bounded (s g : ℚ) (n p : ℕ)
    (hs : 0 < s) (hg : 0 ≤ g) (hn : 0 < n) (hp : 0 < p)
    (hx : s / 9 < (p : ℚ) / n) :
    (n + ⌊g * (n : ℚ)⌋₊) / p + 1 +
        2 * ((2 * ⌊s * (n : ℚ)⌋₊ / p) / 2) ≤
      33 + ⌈9 * (1 + g) / s⌉₊ := by
  let G := ⌊g * (n : ℚ)⌋₊
  let m := ⌊s * (n : ℚ)⌋₊
  let q := (n + G) / p
  let k := 2 * m / p
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hG : (G : ℚ) ≤ g * n := Nat.floor_le (mul_nonneg hg hnQ.le)
  have hm : (m : ℚ) ≤ s * n := Nat.floor_le (mul_nonneg hs.le hnQ.le)
  have hxp : s * n < 9 * p := by
    have he := (lt_div_iff₀ hnQ).mp hx
    linarith
  have hq : (q : ℚ) * p ≤ (n : ℚ) * (1 + g) := by
    have hdiv : (q : ℚ) * p ≤ ((n + G : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_mul_le_self (n + G) p)
    push_cast at hdiv
    nlinarith
  have hscale : ((q : ℚ) * s) * n ≤ (9 * (1 + g)) * n := by
    calc
      _ = (q : ℚ) * (s * n) := by ring
      _ ≤ (q : ℚ) * (9 * p) := mul_le_mul_of_nonneg_left hxp.le (Nat.cast_nonneg q)
      _ = 9 * ((q : ℚ) * p) := by ring
      _ ≤ 9 * ((n : ℚ) * (1 + g)) := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = _ := by ring
  have hqs : (q : ℚ) * s ≤ 9 * (1 + g) :=
    (mul_le_mul_iff_of_pos_right hnQ).mp hscale
  have hqratio : (q : ℚ) ≤ 9 * (1 + g) / s := (le_div_iff₀ hs).mpr hqs
  have hqceil : q ≤ ⌈9 * (1 + g) / s⌉₊ := by
    exact_mod_cast hqratio.trans (Nat.le_ceil (9 * (1 + g) / s))
  have hkp : (k : ℚ) * p ≤ 2 * (m : ℚ) := by
    exact_mod_cast (Nat.div_mul_le_self (2 * m) p)
  have hkQ : (k : ℚ) < 18 := by
    apply (mul_lt_mul_iff_of_pos_right hpQ).mp
    nlinarith
  have hk : k < 18 := by exact_mod_cast hkQ
  change q + 1 + 2 * (k / 2) ≤ 33 + ⌈9 * (1 + g) / s⌉₊
  omega

private theorem foldTopTerm (D : TranslatedArmDesign) (hSupport : armHigherStructuredSupport D)
    {t : ℚ × ℕ × ℚ} (ht : t ∈ D.collectedTerms) (hord : t.2.1 = 2) :
    t.1 = 1 ∧ t.2.2 = D.toCauchy.netCoeff 1 2 ∧ t.2.2 ≠ 0 := by
  have ha : t.1 = 1 := by
    rcases hSupport.2.2 t ht with h | ⟨_, _, hk⟩
    · exact h
    · omega
  have hc := (D.mem_collectedTerms_iff t.1 t.2.1 t.2.2).mp ht
  exact ⟨ha, by simpa only [ha, hord] using hc.2.1, hc.2.2⟩

private def foldTopTerms (D : TranslatedArmDesign) : List (ℚ × ℕ × ℚ) :=
  D.collectedTerms.filter (fun t => t.2.1 == 2)

private def foldTopCoefficient (D : TranslatedArmDesign) : ℚ :=
  ((foldTopTerms D).length : ℚ) * D.toCauchy.netCoeff 1 2

private theorem foldTopCoefficient_ne (D : TranslatedArmDesign)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2) :
    foldTopCoefficient D ≠ 0 := by
  obtain ⟨t, ht, _, horder⟩ := hSupport.2.1
  have hord : t.2.1 = 2 := horder.trans hH
  have hmem : t ∈ foldTopTerms D := by
    exact List.mem_filter.mpr ⟨ht, by simp only [hord, beq_self_eq_true]⟩
  have hnil : foldTopTerms D ≠ [] := by
    intro he
    rw [he] at hmem
    exact List.not_mem_nil hmem
  have hlen : (foldTopTerms D).length ≠ 0 := by
    intro he
    exact hnil (List.length_eq_zero_iff.mp he)
  have hc := foldTopTerm D hSupport ht hord
  unfold foldTopCoefficient
  apply mul_ne_zero
  · exact_mod_cast hlen
  · rw [← hc.2.1]
    exact hc.2.2

#print axioms foldPeriods_bounded
#print axioms foldTopCoefficient_ne


private theorem foldHarmonic_list (c : ℚ) (period : ℕ) :
    ((List.range period).map (fun j : ℕ => c / (1 + (j : ℚ)) ^ 2)).sum =
      c * foldHarmonic period := by
  calc
    _ = ∑ j ∈ Finset.range period, c / (1 + (j : ℚ)) ^ 2 := by
      simpa only [List.toFinset_range] using
        (List.sum_toFinset (fun j : ℕ => c / (1 + (j : ℚ)) ^ 2) List.nodup_range).symm
    _ = _ := by
      unfold foldHarmonic
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comm (1 : ℚ) (j : ℚ)]
      ring

/-- On every open residue interval, the leading order-two unit prefix is
one fixed nonzero scalar times the second harmonic prefix. -/
private theorem foldLeadingPrefix_unit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x r : ℚ) (period : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) :
    armHigherPrefixDigit D M u x r period false false =
      foldTopCoefficient D * foldHarmonic period := by
  have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
    have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
    norm_num only [Rat.den_one] at hb
    omega
  have hfrac : ⌊r / x⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa using div_nonneg hr₀ hx.le
    · simpa using (div_lt_one hx).mpr hr₁
  have hcount : ⌊((period : ℚ) * x + r) / x⌋ = (period : ℤ) := by
    have he : ((period : ℚ) * x + r) / x = r / x + ((period : ℤ) : ℚ) := by
      push_cast
      field_simp [hx.ne']
      <;> ring
    rw [he, Int.floor_add_intCast, hfrac, zero_add]
  let f : (ℚ × ℕ × ℚ) → ℚ := fun t =>
    let phase := (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den
    let count := ⌊((period : ℚ) * x + r - armModeRankMove M 1 +
      armModeRankMove M t.1) / x + 1 - phase⌋
    let start := min 0 count
    let sign : ℚ := if count < 0 then -1 else 1
    sign * ((List.range count.natAbs).map fun (j : ℤ) =>
      t.2.2 / (phase + ((start : ℚ) + (j : ℚ))) ^ 2).sum
  have hterm (t : ℚ × ℕ × ℚ) (ht : t ∈ foldTopTerms D) :
      f t = D.toCauchy.netCoeff 1 2 * foldHarmonic period := by
    have ht' := List.mem_filter.mp ht
    have hord : t.2.1 = 2 := by simpa using ht'.2
    obtain ⟨hs, hc, _⟩ := foldTopTerm D hSupport ht'.1 hord
    have hsign : ¬ (period : ℤ) < 0 := by omega
    simpa [f, hs, hpole, hcount, hc, hsign, ← List.map_eq_flatMap, List.map_map, Function.comp_def, Int.cast_natCast] using
      foldHarmonic_list (D.toCauchy.netCoeff 1 2) period
  have hsum (ts : List (ℚ × ℕ × ℚ))
      (hts : ∀ t ∈ ts, f t = D.toCauchy.netCoeff 1 2 * foldHarmonic period) :
      (ts.map f).sum = (ts.length : ℚ) *
        (D.toCauchy.netCoeff 1 2 * foldHarmonic period) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := hts t (List.mem_cons_self)
      have hi := ih (fun z hz => hts z (List.mem_cons_of_mem t hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ht, hi]
      ring
  unfold armHigherPrefixDigit
  rw [hH]
  simp only [Bool.false_eq_true, if_false, Nat.sub_zero, Nat.add_zero]
  change ((foldTopTerms D).map f).sum = foldTopCoefficient D * foldHarmonic period
  rw [hsum (foldTopTerms D) hterm]
  unfold foldTopCoefficient
  ring

#print axioms foldLeadingPrefix_unit


private def foldInterval (r m p : ℕ) : ℕ × ℕ :=
  let k := 2 * m / p
  let s := 2 * m % p
  if k % 2 = 0 then (r, r + s) else (r + s, r + p)

private theorem foldInterval_bounds (r m p : ℕ) (hp : 0 < p) :
    r ≤ (foldInterval r m p).1 ∧
      (foldInterval r m p).1 ≤ (foldInterval r m p).2 ∧
        (foldInterval r m p).2 ≤ r + p := by
  have hs := Nat.mod_lt (2 * m) hp
  unfold foldInterval
  dsimp only
  split_ifs <;> dsimp only <;> omega

private theorem foldWindow_quotients (r p t : ℕ) (hp : 0 < p)
    (hrt : r ≤ t) (ht : t < r + p) : r / p ≤ t / p ∧ t / p < r / p + 2 := by
  have hrmod := Nat.mod_lt r hp
  have hr := Nat.mod_add_div r p
  refine ⟨Nat.div_le_div_right hrt, ?_⟩
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  nlinarith

/-- No two distinct labels in the folded interval share a residue. -/
private theorem foldWindow_residue_injective (r p t u : ℕ) (hp : 0 < p)
    (hrt : r ≤ t) (ht : t < r + p) (hru : r ≤ u) (hu : u < r + p)
    (he : t % p = u % p) : t = u := by
  have htq := foldWindow_quotients r p t hp hrt ht
  have huq := foldWindow_quotients r p u hp hru hu
  have htdecomp := Nat.mod_add_div t p
  have hudecomp := Nat.mod_add_div u p
  rcases lt_trichotomy (t / p) (u / p) with h | h | h
  · have hq : u / p = t / p + 1 := by omega
    rw [hq, ← he] at hudecomp
    nlinarith
  · rw [h, he] at htdecomp
    omega
  · have hq : t / p = u / p + 1 := by omega
    rw [hq, he] at htdecomp
    nlinarith

private def foldCellIndex (r p t : ℕ) : ℕ :=
  2 * (t / p - r / p) + if (p + 1) / 2 ≤ t % p then 1 else 0

private theorem foldCellIndex_lt (r p t : ℕ) (hp : 0 < p)
    (hrt : r ≤ t) (ht : t < r + p) : foldCellIndex r p t < 4 := by
  have hq := foldWindow_quotients r p t hp hrt ht
  unfold foldCellIndex
  split <;> omega

#print axioms foldWindow_residue_injective
#print axioms foldCellIndex_lt


private theorem foldScaledHarmonic_det_ne (κ m : ℕ) (c : ℚ) (hc : c ≠ 0) :
    (c • foldHarmonicMatrix κ m).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) (foldHarmonicMatrix_det_ne κ m)

/-- The concrete harmonic alternating tail admits the principal probe block
for every pair of fixed rectangular couplings. -/
private theorem foldConcreteProbe_det_ne (κ m : ℕ) (c : ℚ) (hc : c ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (B : Matrix ι (foldOddNodes m) ℚ)
    (C : Matrix (foldOddNodes m) ι ℚ) :
    (Matrix.fromBlocks
      (Matrix.scalar ι (Polynomial.X : Polynomial ℚ) + A.map Polynomial.C)
      (B.map Polynomial.C) (C.map Polynomial.C)
      ((c • foldHarmonicMatrix κ m).map Polynomial.C)).det ≠ 0 :=
  foldProbeBlock_det_ne A B C _ (foldScaledHarmonic_det_ne κ m c hc)

#print axioms foldConcreteProbe_det_ne

/-- Filtering adjacent pairs keeps exactly one ordered arithmetic progression. -/
private theorem foldFilterPairs (κ m : ℕ) (f : ℕ → Bool) (b : Bool)
    (he : ∀ j, f (κ + 2 * j) = b)
    (ho : ∀ j, f (κ + 2 * j + 1) = !b) :
    ((List.range (2 * m)).map (κ + ·)).filter f =
      if b then (List.range m).map (fun j => κ + 2 * j)
      else (List.range m).map (fun j => κ + 2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hm, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.filter_append,
      List.filter_cons, List.filter_nil]
    rw [ih]
    have ho' : f (κ + (2 * m + 1)) = !b := by
      simpa only [Nat.add_assoc] using ho m
    cases b <;> simp [he, ho', List.range_succ, List.map_append] <;> omega

private theorem foldRowParity_even (κ j : ℕ) (parity : Bool) :
    armHigherRowParity (κ + 2 * j) parity = armHigherRowParity κ parity := by
  unfold armHigherRowParity
  congr 1
  omega

private theorem foldRowParity_odd (κ j : ℕ) (parity : Bool) :
    armHigherRowParity (κ + 2 * j + 1) parity = !(armHigherRowParity κ parity) := by
  by_cases h : (κ + (if parity then 1 else 0)) % 2 = 0
  · have hh : (κ + 2 * j + 1 + (if parity then 1 else 0)) % 2 ≠ 0 := by omega
    simp [armHigherRowParity, h, hh]
  · have hh : (κ + 2 * j + 1 + (if parity then 1 else 0)) % 2 = 0 := by omega
    simp [armHigherRowParity, h, hh]
/-- The concrete alternating tail has equal row and column sizes. -/
theorem armHigherFoldPeriods_length (κ m : ℕ) (parity : Bool) :
    let Q : ArmHigherPivotShape := ⟨.folded, κ, 2 * m, 0⟩
    (armHigherPivotPeriods Q parity).1.length = κ + m ∧
      (armHigherPivotPeriods Q parity).2.length = κ + m := by
  have hr := foldFilterPairs κ m (fun j => armHigherRowParity j parity)
    (armHigherRowParity κ parity) (fun j => foldRowParity_even κ j parity)
    (fun j => foldRowParity_odd κ j parity)
  have hc := foldFilterPairs κ m (fun j => !(armHigherRowParity j parity))
    (!(armHigherRowParity κ parity))
    (fun j => congrArg Bool.not (foldRowParity_even κ j parity))
    (fun j => congrArg Bool.not (foldRowParity_odd κ j parity))
  dsimp only [armHigherPivotPeriods]
  rw [hr, hc]
  cases armHigherRowParity κ parity <;> simp

private noncomputable def foldOddEquiv (m : ℕ) : Fin m ≃ foldOddNodes m :=
  Equiv.ofBijective (fun j => ⟨((2 * j.val + 1 : ℕ) : ℚ),
    Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩⟩) (by
      constructor
      · intro i j h
        have hn : 2 * i.val + 1 = 2 * j.val + 1 := by
          have hq : ((2 * i.val + 1 : ℕ) : ℚ) = ((2 * j.val + 1 : ℕ) : ℚ) :=
            congrArg (fun a : foldOddNodes m => a.val) h
          exact_mod_cast hq
        apply Fin.ext
        omega
      · intro a
        obtain ⟨j, hj, ha⟩ := Finset.mem_image.mp a.property
        refine ⟨⟨j, Finset.mem_range.mp hj⟩, ?_⟩
        exact Subtype.ext ha)

/-- The harmonic tail reindexed by the consecutive pair number. -/
private noncomputable def foldFinHarmonicMatrix (κ m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  (foldHarmonicMatrix κ m).submatrix (foldOddEquiv m) (foldOddEquiv m)

private theorem foldFinHarmonicMatrix_det_ne (κ m : ℕ) :
    (foldFinHarmonicMatrix κ m).det ≠ 0 := by
  rw [foldFinHarmonicMatrix, Matrix.det_submatrix_equiv_self]
  exact foldHarmonicMatrix_det_ne κ m

#print axioms armHigherFoldPeriods_length
#print axioms foldFinHarmonicMatrix_det_ne
private def foldPeriodList (κ m e : ℕ) : List ℕ :=
  List.range κ ++ (List.range m).map (fun j => κ + 2 * j + e)

private def foldPeriodAt (κ m e : ℕ) : Fin κ ⊕ Fin m → ℕ :=
  Sum.elim Fin.val (fun j => κ + 2 * j.val + e)

private theorem foldPeriodList_length (κ m e : ℕ) :
    (foldPeriodList κ m e).length = κ + m := by simp [foldPeriodList]

private theorem foldPeriodList_getD (κ m e : ℕ) (i : Fin κ ⊕ Fin m) :
    (foldPeriodList κ m e).getD (finSumFinEquiv i).val 0 = foldPeriodAt κ m e i := by
  cases i with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, foldPeriodAt, Sum.elim_inl]
    unfold foldPeriodList
    rw [← List.getElem_eq_getD (h := by simp <;> omega)]
    rw [List.getElem_append_left (by simpa using i.isLt)]
    simp
  | inr i =>
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, foldPeriodAt, Sum.elim_inr]
    unfold foldPeriodList
    rw [← List.getElem_eq_getD (h := by simp <;> omega)]
    rw [List.getElem_append_right (by simp)]
    simp
private theorem foldPeriods_eq (κ m : ℕ) (parity : Bool) :
    armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity =
      if armHigherRowParity κ parity then
        (foldPeriodList κ m 0, foldPeriodList κ m 1)
      else (foldPeriodList κ m 1, foldPeriodList κ m 0) := by
  have hr := foldFilterPairs κ m (fun j => armHigherRowParity j parity)
    (armHigherRowParity κ parity) (fun j => foldRowParity_even κ j parity)
    (fun j => foldRowParity_odd κ j parity)
  have hc := foldFilterPairs κ m (fun j => !(armHigherRowParity j parity))
    (!(armHigherRowParity κ parity))
    (fun j => congrArg Bool.not (foldRowParity_even κ j parity))
    (fun j => congrArg Bool.not (foldRowParity_odd κ j parity))
  dsimp only [armHigherPivotPeriods]
  rw [hr, hc]
  cases armHigherRowParity κ parity <;> simp [foldPeriodList]

private theorem foldFinHarmonicMatrix_entry (κ m : ℕ) (i j : Fin m) :
    foldFinHarmonicMatrix κ m i j =
      (foldHarmonic (κ + 2 * j.val + 1) - foldHarmonic (κ + 2 * i.val)) /
        (((κ + 2 * j.val + 1 : ℕ) : ℚ) - ((κ + 2 * i.val : ℕ) : ℚ)) := by
  have hne : ((2 * i.val : ℕ) : ℚ) ≠ ((2 * j.val + 1 : ℕ) : ℚ) := by
    intro he
    have hn : 2 * i.val = 2 * j.val + 1 := by exact_mod_cast he
    omega
  have he : ((2 * i.val + 1 : ℕ) : ℚ) - 1 = ((2 * i.val : ℕ) : ℚ) := by
    push_cast
    ring
  change CatalanCore.Uniform.NV.loewnerEntry (foldHarmonicField κ) (fun _ => 0)
    (((2 * i.val + 1 : ℕ) : ℚ) - 1) ((2 * j.val + 1 : ℕ) : ℚ) = _
  rw [he]
  simp only [CatalanCore.Uniform.NV.loewnerEntry, hne, ite_false,
    foldHarmonicField, Nat.floor_natCast]
  have hd : (((κ + 2 * j.val + 1 : ℕ) : ℚ) - ((κ + 2 * i.val : ℕ) : ℚ)) =
      -(((2 * i.val : ℕ) : ℚ) - ((2 * j.val + 1 : ℕ) : ℚ)) := by
    push_cast
    ring
  rw [hd, div_neg, ← neg_div, neg_sub]
  simp only [Nat.add_assoc]

#print axioms foldPeriodList_getD
#print axioms foldPeriods_eq
#print axioms foldFinHarmonicMatrix_entry
/-- The actual leading alternating entries are the scaled harmonic tail. -/
private theorem foldLeadingEntry_tail (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (κ m : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr0 : 0 ≤ armHigherCellMid I) (hr1 : armHigherCellMid I < x)
    (i j : Fin m) :
    armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
        (κ + 2 * i.val) (κ + 2 * j.val + 1) =
      Polynomial.C (foldTopCoefficient D * foldFinHarmonicMatrix κ m i j) := by
  have hne : κ + 2 * i.val ≠ κ + 2 * j.val + 1 := by omega
  simp only [armHigherPivotEntry, hne, ite_false]
  rw [foldLeadingPrefix_unit D M u x (armHigherCellMid I) _ hSupport hH hx hr0 hr1,
    foldLeadingPrefix_unit D M u x (armHigherCellMid I) _ hSupport hH hx hr0 hr1,
    foldFinHarmonicMatrix_entry]
  congr 1
  ring

#print axioms foldLeadingEntry_tail
/-- The canonical even-row/odd-column folded matrix has a nonsingular
principal probe block coupled to the concrete harmonic tail. -/
private theorem foldSumMatrix_det_ne (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (κ m : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr0 : 0 ≤ armHigherCellMid I) (hr1 : armHigherCellMid I < x) :
    Matrix.det (fun i j : Fin κ ⊕ Fin m =>
      armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
        (foldPeriodAt κ m 0 i) (foldPeriodAt κ m 1 j)) ≠ 0 := by
  classical
  let E := armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
  let a (i j : ℕ) : ℚ := (E i j).eval 0
  let A : Matrix (Fin κ) (Fin κ) ℚ := fun i j => a i.val j.val
  let B : Matrix (Fin κ) (Fin m) ℚ := fun i j => a i.val (κ + 2 * j.val + 1)
  let C : Matrix (Fin m) (Fin κ) ℚ := fun i j => a (κ + 2 * i.val) j.val
  let T : Matrix (Fin m) (Fin m) ℚ := foldTopCoefficient D • foldFinHarmonicMatrix κ m
  have hT : T.det ≠ 0 := by
    dsimp only [T]
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (foldTopCoefficient_ne D hSupport hH))
      (foldFinHarmonicMatrix_det_ne κ m)
  have hblocks : (fun i j : Fin κ ⊕ Fin m =>
      E (foldPeriodAt κ m 0 i) (foldPeriodAt κ m 1 j)) =
      Matrix.fromBlocks (Matrix.scalar (Fin κ) (Polynomial.X : Polynomial ℚ) + A.map Polynomial.C)
        (B.map Polynomial.C) (C.map Polynomial.C) (T.map Polynomial.C) := by
    funext i j
    rcases i with i | i <;> rcases j with j | j
    · change E i.val j.val = (Matrix.scalar (Fin κ) (Polynomial.X : Polynomial ℚ) + A.map Polynomial.C) i j
      change E i.val j.val = (if i = j then Polynomial.X else 0) + Polynomial.C (a i.val j.val)
      by_cases hij : i = j
      · subst j
        simp [E, a, A, armHigherPivotEntry, Matrix.scalar, Matrix.diagonal, Matrix.map_apply, add_comm]
      · have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [E, a, A, armHigherPivotEntry, Matrix.scalar, Matrix.diagonal, Matrix.map_apply, hij, hn]
    · have hn : i.val ≠ κ + 2 * j.val + 1 := by omega
      change E i.val (κ + 2 * j.val + 1) = Polynomial.C (B i j)
      simp [B, a, E, armHigherPivotEntry, hn]
    · have hn : κ + 2 * i.val ≠ j.val := by omega
      change E (κ + 2 * i.val) j.val = Polynomial.C (C i j)
      simp [C, a, E, armHigherPivotEntry, hn]
    · change E (κ + 2 * i.val) (κ + 2 * j.val + 1) = Polynomial.C (T i j)
      exact foldLeadingEntry_tail D M u x I κ m hSupport hH hx hr0 hr1 i j
  change Matrix.det (fun i j : Fin κ ⊕ Fin m => E (foldPeriodAt κ m 0 i) (foldPeriodAt κ m 1 j)) ≠ 0
  rw [hblocks]
  exact foldProbeBlock_det_ne A B C T hT

theorem armHigherFoldEntry_symm (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (first : Bool) (i j : ℕ) :
    armHigherPivotEntry D M u x Q I first i j =
      armHigherPivotEntry D M u x Q I first j i := by
  by_cases hij : i = j
  · subst j; rfl
  have hc : (i : ℚ) ≠ (j : ℚ) := by exact_mod_cast hij
  simp only [armHigherPivotEntry, hij, Ne.symm hij, ite_false]
  congr 1
  rw [show (i : ℚ) - j = -((j : ℚ) - i) by ring, div_neg, ← neg_div, neg_sub]

#print axioms foldSumMatrix_det_ne
#print axioms armHigherFoldEntry_symm
private theorem foldListMatrix_det_ne (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (κ m : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr0 : 0 ≤ armHigherCellMid I) (hr1 : armHigherCellMid I < x) :
    Matrix.det (fun i j : Fin (κ + m) =>
      armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
        ((foldPeriodList κ m 0).getD i.val 0)
        ((foldPeriodList κ m 1).getD j.val 0)) ≠ 0 := by
  let A : Matrix (Fin (κ + m)) (Fin (κ + m)) (Polynomial ℚ) := fun i j =>
    armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
      ((foldPeriodList κ m 0).getD i.val 0) ((foldPeriodList κ m 1).getD j.val 0)
  have he : A.submatrix finSumFinEquiv finSumFinEquiv =
      (fun i j : Fin κ ⊕ Fin m =>
        armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
          (foldPeriodAt κ m 0 i) (foldPeriodAt κ m 1 j)) := by
    funext i j
    change armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
      ((foldPeriodList κ m 0).getD (finSumFinEquiv i).val 0)
      ((foldPeriodList κ m 1).getD (finSumFinEquiv j).val 0) = _
    rw [foldPeriodList_getD, foldPeriodList_getD]
  change A.det ≠ 0
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, he]
  exact foldSumMatrix_det_ne D M u x I κ m hSupport hH hx hr0 hr1

private theorem foldListMatrix_reverse_det_ne (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (κ m : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr0 : 0 ≤ armHigherCellMid I) (hr1 : armHigherCellMid I < x) :
    Matrix.det (fun i j : Fin (κ + m) =>
      armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
        ((foldPeriodList κ m 1).getD i.val 0)
        ((foldPeriodList κ m 0).getD j.val 0)) ≠ 0 := by
  let A : Matrix (Fin (κ + m)) (Fin (κ + m)) (Polynomial ℚ) := fun i j =>
    armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
      ((foldPeriodList κ m 0).getD i.val 0) ((foldPeriodList κ m 1).getD j.val 0)
  let R : Matrix (Fin (κ + m)) (Fin (κ + m)) (Polynomial ℚ) := fun i j =>
    armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
      ((foldPeriodList κ m 1).getD i.val 0) ((foldPeriodList κ m 0).getD j.val 0)
  have ht : R = A.transpose := by
    funext i j
    exact armHigherFoldEntry_symm D M u x _ I false _ _
  change R.det ≠ 0
  rw [ht, Matrix.det_transpose]
  exact foldListMatrix_det_ne D M u x I κ m hSupport hH hx hr0 hr1
/-- Replace the length-cast get-indexing by a common finite matrix index. -/
private theorem foldGetMatrix_det_ne (κ m e f : ℕ) (E : ℕ → ℕ → Polynomial ℚ)
    (hdet : Matrix.det (fun i j : Fin (κ + m) =>
      E ((foldPeriodList κ m e).getD i.val 0) ((foldPeriodList κ m f).getD j.val 0)) ≠ 0) :
    Matrix.det (fun i j : Fin (foldPeriodList κ m e).length =>
      E ((foldPeriodList κ m e).get i) ((foldPeriodList κ m f).getD j.val 0)) ≠ 0 := by
  let A : Matrix (Fin (foldPeriodList κ m e).length)
      (Fin (foldPeriodList κ m e).length) (Polynomial ℚ) := fun i j =>
    E ((foldPeriodList κ m e).get i) ((foldPeriodList κ m f).getD j.val 0)
  let ei : Fin (κ + m) ≃ Fin (foldPeriodList κ m e).length :=
    finCongr (foldPeriodList_length κ m e).symm
  have hm : A.submatrix ei ei = (fun i j : Fin (κ + m) =>
      E ((foldPeriodList κ m e).getD i.val 0) ((foldPeriodList κ m f).getD j.val 0)) := by
    funext i j
    change E ((foldPeriodList κ m e)[(ei i).val])
      ((foldPeriodList κ m f).getD (ei j).val 0) = _
    rw [List.getElem_eq_getD 0]
    rfl
  change A.det ≠ 0
  rw [← Matrix.det_submatrix_equiv_self ei A, hm]
  exact hdet

#print axioms foldListMatrix_det_ne
#print axioms foldListMatrix_reverse_det_ne
#print axioms foldGetMatrix_det_ne
/-- Admission for every principal prefix followed by paired alternating
periods. The only chamber input is that its midpoint is inside the period. -/
theorem armHigherFoldPivot_admitted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (κ m : ℕ) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) (hx : 0 < x)
    (hmid : ∀ I ∈ armHigherResidueCells D M u x,
      0 ≤ armHigherCellMid I ∧ armHigherCellMid I < x) :
    armHigherPivotAdmitted D M u x ⟨.folded, κ, 2 * m, 0⟩ := by
  intro I hI parity
  obtain ⟨hr0, hr1⟩ := hmid I hI
  cases hb : armHigherRowParity κ parity
  · have hp : armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity =
        (foldPeriodList κ m 1, foldPeriodList κ m 0) := by rw [foldPeriods_eq, hb]; rfl
    constructor
    · change (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).2.length =
        (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).1.length
      rw [hp]
      simp only [foldPeriodList_length]
    · unfold armHigherPivotDet armHigherLocalPivot
      rw [hp]
      dsimp only
      exact foldGetMatrix_det_ne κ m 1 0 _
        (foldListMatrix_reverse_det_ne D M u x I κ m hSupport hH hx hr0 hr1)
  · have hp : armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity =
        (foldPeriodList κ m 0, foldPeriodList κ m 1) := by rw [foldPeriods_eq, hb]; rfl
    constructor
    · change (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).2.length =
        (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).1.length
      rw [hp]
      simp only [foldPeriodList_length]
    · unfold armHigherPivotDet armHigherLocalPivot
      rw [hp]
      dsimp only
      exact foldGetMatrix_det_ne κ m 0 1 _
        (foldListMatrix_det_ne D M u x I κ m hSupport hH hx hr0 hr1)

#print axioms armHigherFoldPivot_admitted
/-- Uniform physical and augmented period allowance used by the fold debit. -/
def armHigherFoldPeriodBound (M : TranslatedArmMode) : ℕ :=
  33 + ⌈9 * (1 + armModeRankMove M 1) / armModeRankSuffix M⌉₊

/-- Both period counts needed by the any-shape native count estimate are
bounded explicitly on the fold window. -/
theorem armHigherFoldPeriods_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) {x : ℚ} (hx : armModeRankSuffix M / 9 < x) :
    (armHigherFoldShape M x).principalPeriods +
        (armHigherFoldShape M x).alternatingPeriods ≤ armHigherFoldPeriodBound M ∧
      ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1 ≤
        armHigherFoldPeriodBound M := by
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let b := ⌈9 * (1 + g) / s⌉₊
  have hs : 0 < s := armModeRankSuffix_pos M hM
  have hg : 0 ≤ g := armModeRankMove_nonneg M hM 1
  have hxpos : 0 < x := by dsimp only [s] at hs; linarith only [hs, hx]
  have hslow : s ≤ 9 * x := by dsimp only [s]; linarith only [hx]
  have hmain : (g + 1) / x ≤ 9 * (1 + g) / s := by
    apply (div_le_div_iff₀ hxpos hs).mpr
    have hm := mul_le_mul_of_nonneg_left hslow (show 0 ≤ g + 1 by linarith only [hg])
    nlinarith only [hm]
  have htail : (2 * s) / x ≤ (18 : ℚ) :=
    (div_le_iff₀ hxpos).mpr (by linarith only [hslow])
  have hmainFloor : ⌊(g + 1) / x⌋₊ ≤ b := by
    have hf := Nat.floor_le (div_nonneg (show 0 ≤ g + 1 by linarith only [hg]) hxpos.le)
    exact_mod_cast hf.trans (hmain.trans (Nat.le_ceil (9 * (1 + g) / s)))
  have htailFloor : ⌊(2 * s) / x⌋₊ ≤ 18 := by
    have hf := Nat.floor_le (div_nonneg (show 0 ≤ 2 * s by linarith only [hs]) hxpos.le)
    exact_mod_cast hf.trans htail
  have hphysical : ⌊(g + 1 + 2 * s) / x⌋₊ ≤ b + 18 := by
    have hf := Nat.floor_le
      (div_nonneg (show 0 ≤ g + 1 + 2 * s by linarith only [hg, hs]) hxpos.le)
    have hsum : (g + 1 + 2 * s) / x ≤ (b : ℚ) + 18 := by
      rw [add_div]
      have hb : 9 * (1 + g) / s ≤ (b : ℚ) := Nat.le_ceil _
      linarith only [hmain, htail, hb]
    exact_mod_cast hf.trans hsum
  have hpair := Nat.div_mul_le_self ⌊(2 * s) / x⌋₊ 2
  change ⌊(g + 1) / x⌋₊ + 1 + 2 * (⌊(2 * s) / x⌋₊ / 2) ≤ 33 + b ∧
    ⌊(g + 1 + 2 * s) / x⌋₊ + 1 ≤ 33 + b
  omega

/-- The explicit debit dominates the uniform signed count allowance at h=3. -/
theorem armHigherFoldDebit_count (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    120 * armHigherFoldPeriodBound M * (D.depth + 13) ≤ armHigherFoldDebit D M := by
  change 120 * armHigherFoldPeriodBound M * (D.depth + 13) ≤
    1048576 * (D.depth + 13) * armHigherFoldPeriodBound M ^ 2
  have hb : 1 ≤ armHigherFoldPeriodBound M := by unfold armHigherFoldPeriodBound; omega
  have hsq : armHigherFoldPeriodBound M ≤ armHigherFoldPeriodBound M ^ 2 := by
    nlinarith only [hb]
  calc
    120 * armHigherFoldPeriodBound M * (D.depth + 13) =
        120 * (D.depth + 13) * armHigherFoldPeriodBound M := by ring
    _ ≤ 1048576 * (D.depth + 13) * armHigherFoldPeriodBound M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    _ ≤ 1048576 * (D.depth + 13) * armHigherFoldPeriodBound M ^ 2 :=
      Nat.mul_le_mul_left _ hsq

#print axioms armHigherFoldPeriods_le
#print axioms armHigherFoldDebit_count
/-- The debit also absorbs the trimmed-strip and deletion count allowance. -/
theorem armHigherFoldDebit_pivotCount (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) ≤ armHigherFoldDebit D M := by
  change 300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) ≤
    1048576 * (D.depth + 13) * armHigherFoldPeriodBound M ^ 2
  have hb : 1 ≤ armHigherFoldPeriodBound M := by unfold armHigherFoldPeriodBound; omega
  have hsq : armHigherFoldPeriodBound M ≤ armHigherFoldPeriodBound M ^ 2 := by
    nlinarith only [hb]
  calc
    300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) ≤
        300 * armHigherFoldPeriodBound M * (6 * (D.depth + 13)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 1800 * (D.depth + 13) * armHigherFoldPeriodBound M := by ring
    _ ≤ 1048576 * (D.depth + 13) * armHigherFoldPeriodBound M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    _ ≤ 1048576 * (D.depth + 13) * armHigherFoldPeriodBound M ^ 2 :=
      Nat.mul_le_mul_left _ hsq

/-- Rational formula evaluation agrees with the real candidate, including
its integer floors, parity branches and four interval intersections. -/
theorem armHigherFold_cast (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) :
    ((armHigherFold D M u x : ℚ) : ℝ) = armHigherFold D M u (x : ℝ) := by
  have hk : ⌊2 * (armModeRankSuffix M : ℝ) / (x : ℝ)⌋ =
      ⌊2 * armModeRankSuffix M / x⌋ := by
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using
      (Rat.floor_cast (α := ℝ) (2 * armModeRankSuffix M / x))
  have hc : ⌊(1 + (armModeRankMove M 1 : ℝ)) / (x : ℝ)⌋ =
      ⌊(1 + armModeRankMove M 1) / x⌋ := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one] using
      (Rat.floor_cast (α := ℝ) ((1 + armModeRankMove M 1) / x))
  unfold armHigherFold
  simp only [Rat.cast_id, hk, hc]
  split_ifs <;> push_cast <;> rfl

/-- Transport of the fold window between the machine formula and real read. -/
theorem armHigherFoldGuard_cast (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) :
    armHigherFoldGuard D M u (x : ℝ) ↔ armHigherFoldGuard D M u x := by
  unfold armHigherFoldGuard armHigherPolarGuard
  norm_cast

#print axioms armHigherFoldDebit_pivotCount
#print axioms armHigherFold_cast
#print axioms armHigherFoldGuard_cast
/-- Final scalar arithmetic bridge from any native pivot-charge read. -/
theorem armHigherFold_read_of_charge (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n : ℕ) (x charge : ℚ) (w : ℤ)
    (hcharge : charge ≤ -armHigherFold D M u x)
    (hread : -(n : ℝ) * (charge : ℝ) -
      ((300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) : ℕ) : ℝ) ≤ w) :
    (n : ℝ) * armHigherFold D M u (x : ℝ) - (armHigherFoldDebit D M : ℝ) ≤ w := by
  have hc : (charge : ℝ) ≤ -armHigherFold D M u (x : ℝ) := by
    rw [← armHigherFold_cast]
    exact_mod_cast hcharge
  have hd : ((300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) : ℕ) : ℝ) ≤
      (armHigherFoldDebit D M : ℝ) := by
    exact_mod_cast armHigherFoldDebit_pivotCount D M
  have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith only [hm, hd, hread]

#print axioms armHigherFold_read_of_charge
private theorem foldRangeOffset_mem (a l t : ℕ) :
    t ∈ (List.range l).map (a + ·) ↔ a ≤ t ∧ t < a + l := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨t - a, by omega, by omega⟩

private theorem foldScale_lt (κ p period ω : ℕ) (hp : 0 < p) (hω : ω < p) :
    period * p + ω < κ * p ↔ period < κ := by
  constructor
  · intro h
    by_contra hn
    have hm := Nat.mul_le_mul_right p (Nat.le_of_not_gt hn)
    omega
  · intro h
    have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
    nlinarith only [hm, hω]

private theorem foldScale_le (κ p period ω : ℕ) (hp : 0 < p) (hω : ω < p) :
    κ * p ≤ period * p + ω ↔ κ ≤ period := by
  have h := foldScale_lt κ p period ω hp hω
  omega

private theorem foldNativeParity (period p ω : ℕ) (rowParity isRow : Bool)
    (hpodd : p % 2 = 1) :
    (((period * p + ω) % 2 == 0) == (if isRow then rowParity else !rowParity)) =
      (if isRow then armHigherRowParity period ((ω % 2 == 0) != rowParity)
      else !(armHigherRowParity period ((ω % 2 == 0) != rowParity))) := by
  have hw : ω % 2 = 0 ∨ ω % 2 = 1 := by omega
  have hj : period % 2 = 0 ∨ period % 2 = 1 := by omega
  rcases hw with hw | hw <;> rcases hj with hj | hj <;>
    cases rowParity <;> cases isRow <;>
    simp [armHigherRowParity, Nat.add_mod, Nat.mul_mod, hpodd, hw, hj]

/-- Exact dictionary between a native folded pivot label and its period in
one residue fibre. Its orientation includes the residue's actual parity. -/
theorem armHigherFoldNative_period_mem (κ m p : ℕ) (rowParity : Bool)
    (ω period : ℕ) (isRow : Bool) (hp : 0 < p) (hpodd : p % 2 = 1) (hω : ω < p) :
    period * p + ω ∈ (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow ↔
    period ∈ (if isRow then
      (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).1 else
      (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).2) := by
  have hpar := foldNativeParity period p ω rowParity isRow hpodd
  have hm := foldScale_lt κ p period ω hp hω
  have hlo := foldScale_le κ p period ω hp hω
  have hhi := foldScale_lt (κ + 2 * m) p period ω hp hω
  have hsum : κ * p + (2 * m) * p = (κ + 2 * m) * p := by ring
  cases isRow <;>
    simp only [TranslatedLownerPivot.labels, armHigherPivotPeriods,
      Bool.false_eq_true, ite_false, ite_true, Nat.zero_mul, zero_add,
      List.map_id', List.mem_append, List.mem_filter, List.mem_range, foldRangeOffset_mem,
      Nat.zero_le, true_and, Prod.fst, Prod.snd] at *
  all_goals rw [hsum, hm, hlo, hhi]
  all_goals rw [hpar]

#print axioms armHigherFoldNative_period_mem
private theorem foldPeriodList_nodup (κ m e : ℕ) : (foldPeriodList κ m e).Nodup := by
  unfold foldPeriodList
  refine List.nodup_append.mpr ⟨List.nodup_range,
    List.nodup_range.map (fun _ _ h => by omega), ?_⟩
  intro a ha b hb hab
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  have ha' := List.mem_range.mp ha
  omega

/-- Both local folded period enumerations are repetition-free. -/
theorem armHigherFoldPeriods_nodup (κ m : ℕ) (parity : Bool) :
    (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).1.Nodup ∧
      (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).2.Nodup := by
  rw [foldPeriods_eq]
  cases armHigherRowParity κ parity <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals constructor <;> apply foldPeriodList_nodup

/-- Grouping one native residue fibre gives exactly the local folded
period enumeration. The caller reuses the existing native-label Nodup proof. -/
theorem armHigherFoldNative_residue_perm (κ m p : ℕ) (rowParity : Bool)
    (ω : ℕ) (isRow : Bool) (hp : 0 < p) (hpodd : p % 2 = 1) (hω : ω < p)
    (hNative : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).Nodup) :
    (((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).filter
        (fun w => w % p == ω)).Perm
      ((if isRow then
        (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).1 else
        (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).2).map
          (fun period => period * p + ω)) := by
  let periods := if isRow then
    (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).1 else
    (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).2
  have hn : periods.Nodup := by
    have hh := armHigherFoldPeriods_nodup κ m ((ω % 2 == 0) != rowParity)
    cases isRow
    · exact hh.2
    · exact hh.1
  have hinj : Function.Injective (fun period : ℕ => period * p + ω) := by
    intro a b h
    exact mul_right_cancel₀ (Nat.ne_of_gt hp) (Nat.add_right_cancel h)
  apply (List.perm_ext_iff_of_nodup (hNative.filter _) (hn.map hinj)).mpr
  intro w
  constructor
  · intro hw
    obtain ⟨hw, hr⟩ := List.mem_filter.mp hw
    have hres : w % p = ω := beq_iff_eq.mp hr
    have he : w / p * p + ω = w := by
      have hdecomp := Nat.mod_add_div w p
      nlinarith only [hdecomp, hres]
    refine List.mem_map.mpr ⟨w / p, ?_, he⟩
    apply (armHigherFoldNative_period_mem κ m p rowParity ω (w / p) isRow hp hpodd hω).mp
    rw [he]
    exact hw
  · intro hw
    obtain ⟨period, hj, rfl⟩ := List.mem_map.mp hw
    apply List.mem_filter.mpr
    constructor
    · exact (armHigherFoldNative_period_mem κ m p rowParity ω period isRow hp hpodd hω).mpr hj
    · simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hω]

#print axioms armHigherFoldPeriods_nodup
#print axioms armHigherFoldNative_residue_perm
/-- The local periods seen by one residue in the actual native orientation. -/
def armHigherFoldResiduePeriods (κ m : ℕ) (rowParity : Bool) (ω : ℕ)
    (isRow : Bool) : List ℕ :=
  if isRow then
    (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).1 else
    (armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ ((ω % 2 == 0) != rowParity)).2

theorem armHigherFoldResiduePeriods_length (κ m : ℕ) (rowParity : Bool) (ω : ℕ)
    (isRow : Bool) : (armHigherFoldResiduePeriods κ m rowParity ω isRow).length = κ + m := by
  have h := armHigherFoldPeriods_length κ m ((ω % 2 == 0) != rowParity)
  cases isRow
  · exact h.2
  · exact h.1

theorem armHigherFoldResiduePeriods_nodup (κ m : ℕ) (rowParity : Bool) (ω : ℕ)
    (isRow : Bool) : (armHigherFoldResiduePeriods κ m rowParity ω isRow).Nodup := by
  have h := armHigherFoldPeriods_nodup κ m ((ω % 2 == 0) != rowParity)
  cases isRow
  · exact h.2
  · exact h.1

/-- Actual native folded labels are the disjoint union of their residue fibres. -/
noncomputable def armHigherFoldNative_residueEquiv (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1) :
    (Σ ω : Fin p, {j : ℕ // j ∈ armHigherFoldResiduePeriods κ m rowParity ω.val isRow}) ≃
      {w : ℕ // w ∈ (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow} := by
  let F : (Σ ω : Fin p, {j : ℕ // j ∈ armHigherFoldResiduePeriods κ m rowParity ω.val isRow}) →
      {w : ℕ // w ∈ (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow} :=
    fun a => ⟨a.2.val * p + a.1.val,
      (armHigherFoldNative_period_mem κ m p rowParity a.1.val a.2.val isRow hp hpodd a.1.isLt).mpr
        a.2.property⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨ω, j⟩ ⟨ν, k⟩ h
    have he := congrArg Subtype.val h
    change j.val * p + ω.val = k.val * p + ν.val at he
    have hων : ω = ν := by
      apply Fin.ext
      have hh := congrArg (fun w : ℕ => w % p) he
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod,
        zero_add, Nat.mod_eq_of_lt ω.isLt, Nat.mod_eq_of_lt ν.isLt] using hh
    subst ν
    have hjk : j = k := Subtype.ext
      (mul_right_cancel₀ (Nat.ne_of_gt hp) (Nat.add_right_cancel he))
    subst k
    rfl
  · intro w
    let ω : Fin p := ⟨w.val % p, Nat.mod_lt _ hp⟩
    have he : w.val / p * p + ω.val = w.val := by
      have hh := Nat.mod_add_div w.val p
      dsimp only [ω]
      nlinarith only [hh]
    have hj : w.val / p ∈ armHigherFoldResiduePeriods κ m rowParity ω.val isRow := by
      apply (armHigherFoldNative_period_mem κ m p rowParity ω.val (w.val / p) isRow hp hpodd ω.isLt).mp
      rw [he]
      exact w.property
    refine ⟨⟨ω, ⟨w.val / p, hj⟩⟩, ?_⟩
    apply Subtype.ext
    exact he

/-- Finite matrix indices grouped by residue and local folded period.
The caller supplies the existing native-label Nodup theorem. -/
noncomputable def armHigherFoldNative_indexEquiv (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hNative : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).Nodup) :
    Fin p × Fin (κ + m) ≃
      Fin ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).length := by
  let eLocal (ω : Fin p) : Fin (κ + m) ≃
      {j : ℕ // j ∈ armHigherFoldResiduePeriods κ m rowParity ω.val isRow} :=
    (finCongr (armHigherFoldResiduePeriods_length κ m rowParity ω.val isRow).symm).trans
      (List.Nodup.getEquiv _ (armHigherFoldResiduePeriods_nodup κ m rowParity ω.val isRow))
  let ePair : (Fin p × Fin (κ + m)) ≃ (Σ _ : Fin p, Fin (κ + m)) :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => (a.1, a.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ePair.trans ((Equiv.sigmaCongrRight eLocal).trans
    ((armHigherFoldNative_residueEquiv κ m p rowParity isRow hp hpodd).trans
      (List.Nodup.getEquiv _ hNative).symm))

#print axioms armHigherFoldNative_residueEquiv
#print axioms armHigherFoldNative_indexEquiv
/-- Integral matrices congruent modulo positive valuation have unit
determinants simultaneously. Used after grouping the actual folded labels. -/
theorem armHigherFoldMatrix_unit_of_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι K) (hA : ∀ i j, 0 ≤ v (A i j))
    (hB : ∀ i j, 0 ≤ v (B i j))
    (hDiff : ∀ i j, (1 : WithTop ℤ) ≤ v (A i j - B i j))
    (hBunit : v B.det = 0) : v A.det = 0 := by
  classical
  let S : Subring K :=
    { carrier := {a | 0 ≤ v a}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by
        intro a b ha hb
        exact (le_min ha hb).trans (v.map_add a b)
      neg_mem' := by
        intro a ha
        change 0 ≤ v (-a)
        rw [AddValuation.map_neg]
        exact ha
      mul_mem' := by
        intro a b ha hb
        change 0 ≤ v (a * b)
        rw [AddValuation.map_mul]
        exact add_nonneg ha hb }
  let J : Ideal S :=
    { carrier := {a | (1 : WithTop ℤ) ≤ v (a : K)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        exact (le_min ha hb).trans (v.map_add (a : K) (b : K))
      smul_mem' := by
        intro a b hb
        change (1 : WithTop ℤ) ≤ v ((a : K) * (b : K))
        rw [AddValuation.map_mul]
        have ha : 0 ≤ v (a : K) := a.property
        simpa only [zero_add] using add_le_add ha hb }
  let AA : Matrix ι ι S := fun i j => ⟨A i j, hA i j⟩
  let BB : Matrix ι ι S := fun i j => ⟨B i j, hB i j⟩
  have hmapA : S.subtype.mapMatrix AA = A := by funext i j; rfl
  have hmapB : S.subtype.mapMatrix BB = B := by funext i j; rfl
  have hAdet : (AA.det : K) = A.det := by
    rw [← hmapA, ← RingHom.map_det]
    rfl
  have hBdet : (BB.det : K) = B.det := by
    rw [← hmapB, ← RingHom.map_det]
    rfl
  let q := Ideal.Quotient.mk J
  have hred : q.mapMatrix AA = q.mapMatrix BB := by
    funext i j
    change q (AA i j) = q (BB i j)
    apply Ideal.Quotient.eq.mpr
    change (1 : WithTop ℤ) ≤ v (A i j - B i j)
    exact hDiff i j
  have hDetEq : q AA.det = q BB.det := by
    rw [RingHom.map_det, RingHom.map_det, hred]
  have hBnot : BB.det ∉ J := by
    intro h
    change (1 : WithTop ℤ) ≤ v (BB.det : K) at h
    rw [hBdet, hBunit] at h
    norm_cast at h
  have hAnot : AA.det ∉ J := by
    intro h
    apply hBnot
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hDetEq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hIntegral : 0 ≤ v A.det := by
    rw [← hAdet]
    exact AA.det.property
  have hNotOne : ¬ (1 : WithTop ℤ) ≤ v A.det := by
    intro h
    apply hAnot
    change (1 : WithTop ℤ) ≤ v (AA.det : K)
    rwa [hAdet]
  have hne : v A.det ≠ ⊤ := by
    intro h
    apply hNotOne
    rw [h]
    exact le_top
  lift (v A.det) to ℤ using hne with z hz
  norm_cast at hIntegral hNotOne ⊢
  omega

#print axioms armHigherFoldMatrix_unit_of_congr
/-- The finite residue regrouping evaluates to the actual native label. -/
theorem armHigherFoldNative_indexEquiv_get (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hNative : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).Nodup)
    (a : Fin p × Fin (κ + m)) :
    ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).get
        (armHigherFoldNative_indexEquiv κ m p rowParity isRow hp hpodd hNative a) =
      (armHigherFoldResiduePeriods κ m rowParity a.1.val isRow).get
          (Fin.cast (armHigherFoldResiduePeriods_length κ m rowParity a.1.val isRow).symm a.2) * p +
        a.1.val := by
  let ls := armHigherFoldResiduePeriods κ m rowParity a.1.val isRow
  let loc : Fin (κ + m) ≃ {j : ℕ // j ∈ ls} :=
    (finCongr (armHigherFoldResiduePeriods_length κ m rowParity a.1.val isRow).symm).trans
      (List.Nodup.getEquiv ls (armHigherFoldResiduePeriods_nodup κ m rowParity a.1.val isRow))
  let z : (Σ ω : Fin p, {j : ℕ // j ∈ armHigherFoldResiduePeriods κ m rowParity ω.val isRow}) :=
    ⟨a.1, loc a.2⟩
  let t := armHigherFoldNative_residueEquiv κ m p rowParity isRow hp hpodd z
  have h := (List.Nodup.getEquiv _ hNative).apply_symm_apply t
  exact congrArg Subtype.val h

#print axioms armHigherFoldNative_indexEquiv_get
/-- A positive-valuation perturbation of independent residue blocks
preserves their unit determinant, including empty local blocks. -/
theorem armHigherFoldMatrix_blocks_unit {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ι ρ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix (ι × ρ) (ι × ρ) K) (B : ρ → Matrix ι ι K)
    (hA : ∀ i j, 0 ≤ v (A i j)) (hB : ∀ r i j, 0 ≤ v (B r i j))
    (hDiff : ∀ i j, (1 : WithTop ℤ) ≤ v (A i j - Matrix.blockDiagonal B i j))
    (hUnit : ∀ r, v (B r).det = 0) : v A.det = 0 := by
  apply armHigherFoldMatrix_unit_of_congr v A (Matrix.blockDiagonal B) hA
  · intro a b
    rw [Matrix.blockDiagonal_apply]
    split_ifs
    · exact hB _ _ _
    · simp
  · exact hDiff
  · rw [Matrix.det_blockDiagonal]
    have hp (s : Finset ρ) : v (s.prod fun r => (B r).det) = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hr ih =>
        rw [Finset.prod_insert hr, AddValuation.map_mul, hUnit r, ih, zero_add]
    exact hp Finset.univ

#print axioms armHigherFoldMatrix_blocks_unit
/-- A local pair/residue index names its actual native pivot label. -/
def armHigherFoldResidueNode (κ m p : ℕ) (rowParity isRow : Bool)
    (a : Fin (κ + m) × Fin p) : ℕ :=
  (armHigherFoldResiduePeriods κ m rowParity a.2.val isRow).get
      (Fin.cast (armHigherFoldResiduePeriods_length κ m rowParity a.2.val isRow).symm a.1) * p +
    a.2.val

theorem armHigherFoldResidueNode_mem (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1) (a : Fin (κ + m) × Fin p) :
    armHigherFoldResidueNode κ m p rowParity isRow a ∈
      (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow := by
  apply (armHigherFoldNative_period_mem κ m p rowParity a.2.val _ isRow hp hpodd a.2.isLt).mpr
  exact List.get_mem _ _

theorem armHigherFoldNative_indexEquiv_getD (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hNative : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).Nodup)
    (a : Fin p × Fin (κ + m)) :
    ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).getD
        (armHigherFoldNative_indexEquiv κ m p rowParity isRow hp hpodd hNative a).val 0 =
      armHigherFoldResidueNode κ m p rowParity isRow (a.2, a.1) := by
  rw [← List.getElem_eq_getD
    (h := (armHigherFoldNative_indexEquiv κ m p rowParity isRow hp hpodd hNative a).isLt) 0]
  exact armHigherFoldNative_indexEquiv_get κ m p rowParity isRow hp hpodd hNative a

/-- Public arithmetic exports for the arbitrary-Q native period dictionary. -/
theorem armHigherFoldRangeOffset_mem (a l t : ℕ) :
    t ∈ (List.range l).map (a + ·) ↔ a ≤ t ∧ t < a + l := foldRangeOffset_mem a l t

theorem armHigherFoldScale_lt (κ p period ω : ℕ) (hp : 0 < p) (hω : ω < p) :
    period * p + ω < κ * p ↔ period < κ := foldScale_lt κ p period ω hp hω

theorem armHigherFoldScale_le (κ p period ω : ℕ) (hp : 0 < p) (hω : ω < p) :
    κ * p ≤ period * p + ω ↔ κ ≤ period := foldScale_le κ p period ω hp hω

theorem armHigherFoldNativeParity (period p ω : ℕ) (rowParity isRow : Bool)
    (hpodd : p % 2 = 1) :
    (((period * p + ω) % 2 == 0) == (if isRow then rowParity else !rowParity)) =
      (if isRow then armHigherRowParity period ((ω % 2 == 0) != rowParity)
      else !(armHigherRowParity period ((ω % 2 == 0) != rowParity))) :=
  foldNativeParity period p ω rowParity isRow hpodd

#print axioms armHigherFoldResidueNode_mem
#print axioms armHigherFoldNative_indexEquiv_getD
/-- The raw congruence already makes every local block entry integral. -/
theorem armHigherFoldMatrix_blocks_unit_of_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ι ρ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix (ι × ρ) (ι × ρ) K) (B : ρ → Matrix ι ι K)
    (hA : ∀ i j, 0 ≤ v (A i j))
    (hDiff : ∀ i j, (1 : WithTop ℤ) ≤ v (A i j - Matrix.blockDiagonal B i j))
    (hUnit : ∀ r, v (B r).det = 0) : v A.det = 0 := by
  apply armHigherFoldMatrix_blocks_unit v A B hA _ hDiff hUnit
  intro r i j
  have hd := hDiff (i, r) (j, r)
  rw [Matrix.blockDiagonal_apply_eq] at hd
  have hd0 : 0 ≤ v (A (i, r) (j, r) - B r i j) :=
    (by norm_num : (0 : WithTop ℤ) ≤ 1).trans hd
  have hb := v.map_le_sub (hA (i, r) (j, r)) hd0
  simpa only [sub_sub_cancel] using hb

#print axioms armHigherFoldMatrix_blocks_unit_of_congr
/-- Raw leading residue congruence and the admitted local block units imply
the determinant unit of the actual native folded pivot. -/
theorem armHigherFoldNative_pivot_unit_of_blocks {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (κ m p : ℕ) (rowParity : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hR : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p true).Nodup)
    (hC : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p false).Nodup)
    (hSquare : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p false).length =
      ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p true).length)
    (A : ℕ → ℕ → K) (B : Fin p → Matrix (Fin (κ + m)) (Fin (κ + m)) K)
    (hA : ∀ w ∈ (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p true,
      ∀ z ∈ (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p false, 0 ≤ v (A w z))
    (hDiff : ∀ a b : Fin (κ + m) × Fin p,
      (1 : WithTop ℤ) ≤ v (A (armHigherFoldResidueNode κ m p rowParity true a)
        (armHigherFoldResidueNode κ m p rowParity false b) - Matrix.blockDiagonal B a b))
    (hUnit : ∀ ω, v (B ω).det = 0) :
    v (translatedLownerPivotBlock A
      ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p true)
      ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p false)).det = 0 := by
  classical
  let Q : TranslatedLownerPivot := ⟨0, κ, 2 * m, rowParity, 0⟩
  let R := Q.labels p true
  let C := Q.labels p false
  let eR : (Fin (κ + m) × Fin p) ≃ Fin R.length :=
    (Equiv.prodComm _ _).trans (armHigherFoldNative_indexEquiv κ m p rowParity true hp hpodd hR)
  let eC : (Fin (κ + m) × Fin p) ≃ Fin R.length :=
    ((Equiv.prodComm _ _).trans (armHigherFoldNative_indexEquiv κ m p rowParity false hp hpodd hC)).trans
      (finCongr hSquare)
  let N := translatedLownerPivotBlock A R C
  let N' : Matrix (Fin (κ + m) × Fin p) (Fin (κ + m) × Fin p) K := N.submatrix eR eC
  have hEntry (a b : Fin (κ + m) × Fin p) :
      N' a b = A (armHigherFoldResidueNode κ m p rowParity true a)
        (armHigherFoldResidueNode κ m p rowParity false b) := by
    change A
      (R.getD (armHigherFoldNative_indexEquiv κ m p rowParity true hp hpodd hR (a.2, a.1)).val 0)
      (C.getD (armHigherFoldNative_indexEquiv κ m p rowParity false hp hpodd hC (b.2, b.1)).val 0) = _
    rw [armHigherFoldNative_indexEquiv_getD, armHigherFoldNative_indexEquiv_getD]
  have hNativeUnit : v N'.det = 0 := by
    apply armHigherFoldMatrix_blocks_unit_of_congr v N' B
    · intro a b
      rw [hEntry]
      exact hA _ (armHigherFoldResidueNode_mem κ m p rowParity true hp hpodd a)
        _ (armHigherFoldResidueNode_mem κ m p rowParity false hp hpodd b)
    · intro a b
      rw [hEntry]
      exact hDiff a b
    · exact hUnit
  have hval : v N'.det = v N.det := by
    change v ((N.reindex eR.symm eC.symm).det) = v N.det
    rw [Matrix.det_reindex, AddValuation.map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (eC.symm.trans eR)) with hs | hs <;> simp [hs]
  change v N.det = 0
  rw [← hval]
  exact hNativeUnit

#print axioms armHigherFoldNative_pivot_unit_of_blocks
/-- Exact complete-pivot dimension, obtained from the residue equivalence. -/
theorem armHigherFoldNative_labels_length (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (hNative : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).Nodup) :
    ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow).length = p * (κ + m) := by
  have h := Fintype.card_congr (armHigherFoldNative_indexEquiv κ m p rowParity isRow hp hpodd hNative)
  simpa only [Fintype.card_prod, Fintype.card_fin] using h.symm

/-- The same A1 local leading matrix on the common κ+m index set. -/
noncomputable def armHigherFoldLocalMatrix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (κ m : ℕ) (I : ArmHigherResidueCell) (parity : Bool) :
    Matrix (Fin (κ + m)) (Fin (κ + m)) (Polynomial ℚ) :=
  (armHigherLocalPivot D M u x ⟨.folded, κ, 2 * m, 0⟩ I parity).leading.submatrix
    (finCongr (armHigherFoldPeriods_length κ m parity).1.symm)
    (finCongr (armHigherFoldPeriods_length κ m parity).1.symm)

theorem armHigherFoldLocalMatrix_det (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (κ m : ℕ) (I : ArmHigherResidueCell) (parity : Bool) :
    (armHigherFoldLocalMatrix D M u x κ m I parity).det =
      armHigherPivotDet D M u x ⟨.folded, κ, 2 * m, 0⟩ I parity := by
  unfold armHigherFoldLocalMatrix armHigherPivotDet
  exact Matrix.det_submatrix_equiv_self
    (finCongr (armHigherFoldPeriods_length κ m parity).1.symm)
    (armHigherLocalPivot D M u x ⟨.folded, κ, 2 * m, 0⟩ I parity).leading

theorem armHigherFoldLocalMatrix_apply (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (κ m : ℕ) (I : ArmHigherResidueCell) (parity : Bool)
    (i j : Fin (κ + m)) :
    armHigherFoldLocalMatrix D M u x κ m I parity i j =
      armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
        ((armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).1.getD i.val 0)
        ((armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).2.getD j.val 0) := by
  let e := finCongr (armHigherFoldPeriods_length κ m parity).1.symm
  change armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
    ((armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).1.get (e i))
    ((armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).2.getD (e j).val 0) = _
  change armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
    ((armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).1[(e i).val])
    ((armHigherPivotPeriods ⟨.folded, κ, 2 * m, 0⟩ parity).2.getD (e j).val 0) = _
  rw [List.getElem_eq_getD 0]
  rfl

theorem armHigherFoldLocalMatrix_map_det {K : Type*} [CommRing K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (κ m : ℕ)
    (I : ArmHigherResidueCell) (parity : Bool) (f : Polynomial ℚ →+* K) :
    ((armHigherFoldLocalMatrix D M u x κ m I parity).map f).det =
      f (armHigherPivotDet D M u x ⟨.folded, κ, 2 * m, 0⟩ I parity) := by
  change (f.mapMatrix (armHigherFoldLocalMatrix D M u x κ m I parity)).det = _
  rw [← RingHom.map_det, armHigherFoldLocalMatrix_det]

#print axioms armHigherFoldNative_labels_length
#print axioms armHigherFoldLocalMatrix_det
#print axioms armHigherFoldLocalMatrix_apply
#print axioms armHigherFoldLocalMatrix_map_det
/-- Every retained local period belongs to the complete augmented range. -/
theorem armHigherFoldResiduePeriods_lt (κ m : ℕ) (rowParity : Bool) (ω j : ℕ)
    (isRow : Bool) (hj : j ∈ armHigherFoldResiduePeriods κ m rowParity ω isRow) :
    j < κ + 2 * m := by
  unfold armHigherFoldResiduePeriods at hj
  split at hj
  all_goals
    dsimp only [armHigherPivotPeriods] at hj
    rcases List.mem_append.mp hj with hj | hj
    · have hh := List.mem_range.mp hj
      omega
    · have hh := (List.mem_filter.mp hj).1
      exact (foldRangeOffset_mem κ (2 * m) j).mp hh |>.2

theorem armHigherFoldResidueNode_mod (κ m p : ℕ) (rowParity isRow : Bool)
    (a : Fin (κ + m) × Fin p) :
    armHigherFoldResidueNode κ m p rowParity isRow a % p = a.2.val := by
  simp [armHigherFoldResidueNode, Nat.add_mod, Nat.mod_eq_of_lt a.2.isLt]

theorem armHigherFoldResidueNode_div (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (a : Fin (κ + m) × Fin p) :
    armHigherFoldResidueNode κ m p rowParity isRow a / p =
      (armHigherFoldResiduePeriods κ m rowParity a.2.val isRow).get
        (Fin.cast (armHigherFoldResiduePeriods_length κ m rowParity a.2.val isRow).symm a.1) := by
  unfold armHigherFoldResidueNode
  rw [Nat.add_comm _ a.2.val, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt a.2.isLt, zero_add]

theorem armHigherFoldResidueNode_period_lt (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (a : Fin (κ + m) × Fin p) :
    armHigherFoldResidueNode κ m p rowParity isRow a / p < κ + 2 * m := by
  rw [armHigherFoldResidueNode_div κ m p rowParity isRow hp a]
  exact armHigherFoldResiduePeriods_lt κ m rowParity a.2.val _ isRow (List.get_mem _ _)

/-- Local block entries use the actual period numbers of their native nodes. -/
theorem armHigherFoldLocalMatrix_node_entry (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (κ m p : ℕ) (I : ArmHigherResidueCell) (rowParity : Bool)
    (hp : 0 < p) (ω : Fin p) (i j : Fin (κ + m)) :
    armHigherFoldLocalMatrix D M u x κ m I ((ω.val % 2 == 0) != rowParity) i j =
      armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false
        (armHigherFoldResidueNode κ m p rowParity true (i, ω) / p)
        (armHigherFoldResidueNode κ m p rowParity false (j, ω) / p) := by
  rw [armHigherFoldLocalMatrix_apply,
    armHigherFoldResidueNode_div κ m p rowParity true hp (i, ω),
    armHigherFoldResidueNode_div κ m p rowParity false hp (j, ω)]
  apply congrArg₂ (armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false)
  · exact (List.getElem_eq_getD 0).symm
  · exact (List.getElem_eq_getD 0).symm

#print axioms armHigherFoldResidueNode_period_lt
#print axioms armHigherFoldLocalMatrix_node_entry
theorem armHigherFoldResidueNode_recompose (κ m p : ℕ) (rowParity isRow : Bool)
    (a : Fin (κ + m) × Fin p) :
    armHigherFoldResidueNode κ m p rowParity isRow a / p * p + a.2.val =
      armHigherFoldResidueNode κ m p rowParity isRow a := by
  have h := Nat.mod_add_div (armHigherFoldResidueNode κ m p rowParity isRow a) p
  rw [armHigherFoldResidueNode_mod] at h
  nlinarith only [h]
private theorem foldInsert_length_lower (a : ℚ) (cuts : List ℚ) :
    cuts.length ≤ (armHigherInsertCut a cuts).length := by
  induction cuts with
  | nil => simp [armHigherInsertCut]
  | cons b cuts ih =>
    simp only [armHigherInsertCut]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem foldInsertFold_length_lower (cuts seed : List ℚ) :
    seed.length ≤ (cuts.foldr armHigherInsertCut seed).length := by
  induction cuts with
  | nil => simp
  | cons a cuts ih =>
    change seed.length ≤ (armHigherInsertCut a (cuts.foldr armHigherInsertCut seed)).length
    exact ih.trans (foldInsert_length_lower a _)

private theorem foldConsecutiveCells_ne_nil (cuts : List ℚ) (hlen : 2 ≤ cuts.length) :
    armHigherConsecutiveCells cuts ≠ [] := by
  cases cuts with
  | nil => simp at hlen
  | cons a cuts =>
    cases cuts with
    | nil => simp at hlen
    | cons b cuts => simp [armHigherConsecutiveCells]

/-- The formula partition has an actual cell at every positive scale. -/
theorem armHigherFoldResidueCells_nonempty (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) : ∃ I, I ∈ armHigherResidueCells D M u x := by
  have hne : armHigherResidueCells D M u x ≠ [] := by
    unfold armHigherResidueCells
    rw [if_neg (not_le_of_gt hx)]
    apply foldConsecutiveCells_ne_nil
    simpa only [List.length_cons, List.length_nil] using
      (foldInsertFold_length_lower (armHigherResidueCuts D M x) [0, x])
  cases hcells : armHigherResidueCells D M u x with
  | nil => simp_all
  | cons I rest => exact ⟨I, by simp [hcells]⟩

#print axioms armHigherFoldResidueCells_nonempty
/-- Every actual complete folded-pivot label has a bounded period. -/
theorem armHigherFoldNative_label_period_lt (κ m p : ℕ) (rowParity isRow : Bool)
    (hp : 0 < p) (hpodd : p % 2 = 1) (w : ℕ)
    (hw : w ∈ (⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p isRow) :
    w / p < κ + 2 * m := by
  have he : w / p * p + w % p = w := by
    have h := Nat.mod_add_div w p
    nlinarith only [h]
  have hj := (armHigherFoldNative_period_mem κ m p rowParity (w % p) (w / p) isRow hp hpodd
    (Nat.mod_lt _ hp)).mp (by rw [he]; exact hw)
  exact armHigherFoldResiduePeriods_lt κ m rowParity (w % p) (w / p) isRow hj
/-- Leading prefixes agree throughout the closed-open unit period,
including its left endpoint. Reuses the existing exact unit-prefix sum. -/
theorem armHigherFoldLeadingPrefix_const (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) (x r s : ℚ)
    (hx : 0 < x) (hr : 0 ≤ r) (hrx : r < x) (hs : 0 ≤ s) (hsx : s < x)
    (period : ℕ) (derivative : Bool) :
    armHigherPrefixDigit D M u x r period false derivative =
      armHigherPrefixDigit D M u x s period false derivative := by
  rw [armHigherLeadingPrefix_as_sum_nonneg D M hSupport u x r hx hr hrx period derivative,
    armHigherLeadingPrefix_as_sum_nonneg D M hSupport u x s hx hs hsx period derivative]

#print axioms armHigherFoldLeadingPrefix_const
end CatalanCore.Uniform.Content.Generic.UR

















































