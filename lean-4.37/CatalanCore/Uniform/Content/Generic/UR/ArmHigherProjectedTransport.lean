module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPivot
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldWeight
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherBordered
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherTypeMass
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientDigits
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- The off-residue branch of the formula weight, before subtraction from h. -/
noncomputable def armHigherFarScore (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) : ℕ := by
  classical
  let vr := armHigherProjectDigits D M u x Q true R
  let vc := armHigherProjectDigits D M u x Q false C
  let wedge (a b : Polynomial ℚ × Polynomial ℚ) := a.1 * b.2 - a.2 * b.1
  exact if wedge vr.leading vc.leading ≠ 0 then 1
    else if wedge vr.leading vc.first + wedge vr.first vc.leading ≠ 0 then 2 else 3

/-- Every far score is one, two, or three. -/
theorem armHigherFarScore_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) :
    1 ≤ armHigherFarScore D M u x Q R C ∧ armHigherFarScore D M u x Q R C ≤ 3 := by
  classical
  unfold armHigherFarScore
  dsimp only
  split_ifs <;> omega

/-- Away from the common cell and parity, A2 uses precisely the far score. -/
theorem armHigherPivotWeight_of_far (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (h : ¬ (R.cell = C.cell ∧ R.parity = C.parity)) :
    armHigherPivotWeight D M u x Q R C =
      armHigherOrder D + 1 - armHigherFarScore D M u x Q R C := by
  classical
  unfold armHigherPivotWeight armHigherFarScore
  dsimp only
  rw [if_neg h]

/-- A two-coefficient expansion gives the three successive off-residue bounds.
The native displacement identity supplies z, its two wedge coefficients, and
this remainder bound; no equality with a reader is involved. -/
private theorem edgeFar_expansion_bound {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P z a b : K)
    (hP : v P = 1) (ha : 0 ≤ v a) (hb : 0 ≤ v b)
    (hr : (2 : WithTop ℤ) ≤ v (z - a - P * b)) :
    (1 : WithTop ℤ) ≤ v (P * z) ∧
      (a = 0 → (2 : WithTop ℤ) ≤ v (P * z)) ∧
      (a = 0 → b = 0 → (3 : WithTop ℤ) ≤ v (P * z)) := by
  let r := z - a - P * b
  have he : z = a + P * b + r := by dsimp only [r]; ring
  have hpb : (1 : WithTop ℤ) ≤ v (P * b) := by
    rw [AddValuation.map_mul, hP]
    simpa only [add_zero] using add_le_add (le_refl (1 : WithTop ℤ)) hb
  have hr₀ : (0 : WithTop ℤ) ≤ v r :=
    (by norm_num : (0 : WithTop ℤ) ≤ 2).trans hr
  have hz₀ : (0 : WithTop ℤ) ≤ v z := by
    rw [he]
    have hsum := (le_min ha ((by norm_num : (0 : WithTop ℤ) ≤ 1).trans hpb)).trans
      (v.map_add a (P * b))
    exact (le_min hsum hr₀).trans (v.map_add (a + P * b) r)
  have hz₁ (ha0 : a = 0) : (1 : WithTop ℤ) ≤ v z := by
    rw [he, ha0, zero_add]
    exact (le_min hpb ((by norm_num : (1 : WithTop ℤ) ≤ 2).trans hr)).trans
      (v.map_add (P * b) r)
  have hz₂ (ha0 : a = 0) (hb0 : b = 0) : (2 : WithTop ℤ) ≤ v z := by
    simpa only [ha0, hb0, sub_zero, mul_zero] using hr
  simp only [AddValuation.map_mul, hP]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using add_le_add (le_refl (1 : WithTop ℤ)) hz₀
  · intro ha0
    simpa only [show (1 : WithTop ℤ) + 1 = 2 by norm_num] using
      add_le_add (le_refl (1 : WithTop ℤ)) (hz₁ ha0)
  · intro ha0 hb0
    simpa only [show (1 : WithTop ℤ) + 2 = 3 by norm_num] using
      add_le_add (le_refl (1 : WithTop ℤ)) (hz₂ ha0 hb0)

#print axioms armHigherFarScore_bounds
#print axioms armHigherPivotWeight_of_far
#print axioms edgeFar_expansion_bound

/-! P6: transport the actual ambient two-digit comparison through the global
pivot inverse and residual projections. The private valuation algebra is a
checkpoint; the native complete-residue specialization remains to be proved. -/
/-- Multiplication preserves an explicitly supplied two-digit expansion.
This is valuation algebra used for the projected rank-two generators. -/
private theorem edgeFar_product_expansion {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P a b a₀ a₁ b₀ b₁ : K)
    (hP : v P = 1) (ha₀ : 0 ≤ v a₀) (ha₁ : 0 ≤ v a₁)
    (hb₀ : 0 ≤ v b₀) (hb₁ : 0 ≤ v b₁)
    (hEA : (2 : WithTop ℤ) ≤ v (a - a₀ - P * a₁))
    (hEB : (2 : WithTop ℤ) ≤ v (b - b₀ - P * b₁)) :
    (2 : WithTop ℤ) ≤ v (a * b - a₀ * b₀ - P * (a₀ * b₁ + a₁ * b₀)) := by
  let ea := a - a₀ - P * a₁
  let eb := b - b₀ - P * b₁
  change (2 : WithTop ℤ) ≤ v ea at hEA
  change (2 : WithTop ℤ) ≤ v eb at hEB
  have hbaseA : (0 : WithTop ℤ) ≤ v (a₀ + P * a₁) := by
    have hmul : (0 : WithTop ℤ) ≤ v (P * a₁) := by
      rw [AddValuation.map_mul, hP]
      exact add_nonneg (by norm_num) ha₁
    exact (le_min ha₀ hmul).trans (v.map_add _ _)
  have hbaseB : (0 : WithTop ℤ) ≤ v (b₀ + P * b₁) := by
    have hmul : (0 : WithTop ℤ) ≤ v (P * b₁) := by
      rw [AddValuation.map_mul, hP]
      exact add_nonneg (by norm_num) hb₁
    exact (le_min hb₀ hmul).trans (v.map_add _ _)
  have hb : (0 : WithTop ℤ) ≤ v b := by
    have he : b = b₀ + P * b₁ + eb := by dsimp only [eb]; ring
    rw [he]
    exact (le_min hbaseB ((by norm_num : (0 : WithTop ℤ) ≤ 2).trans hEB)).trans
      (v.map_add _ _)
  have h₁ : (2 : WithTop ℤ) ≤ v (ea * b) := by
    rw [AddValuation.map_mul]
    simpa only [add_zero] using add_le_add hEA hb
  have h₂ : (2 : WithTop ℤ) ≤ v ((a₀ + P * a₁) * eb) := by
    rw [AddValuation.map_mul]
    simpa only [zero_add] using add_le_add hbaseA hEB
  have h₃ : (2 : WithTop ℤ) ≤ v (P ^ 2 * a₁ * b₁) := by
    rw [mul_assoc, AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
    apply le_add_of_nonneg_right
    rw [AddValuation.map_mul]
    exact add_nonneg ha₁ hb₁
  have he : a * b - a₀ * b₀ - P * (a₀ * b₁ + a₁ * b₀) =
      ea * b + (a₀ + P * a₁) * eb + P ^ 2 * a₁ * b₁ := by
    dsimp only [ea, eb]
    ring
  rw [he]
  exact (le_min ((le_min h₁ h₂).trans (v.map_add _ _)) h₃).trans (v.map_add _ _)

/-- The two coefficients of a projected wedge follow from the two
coefficients of its actual row and column generators. -/
private theorem edgeFar_wedge_expansion {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P : K) (u w u₀ u₁ w₀ w₁ : K × K)
    (hP : v P = 1)
    (hu₀ : 0 ≤ v u₀.1 ∧ 0 ≤ v u₀.2) (hu₁ : 0 ≤ v u₁.1 ∧ 0 ≤ v u₁.2)
    (hw₀ : 0 ≤ v w₀.1 ∧ 0 ≤ v w₀.2) (hw₁ : 0 ≤ v w₁.1 ∧ 0 ≤ v w₁.2)
    (hU : (2 : WithTop ℤ) ≤ v (u.1 - u₀.1 - P * u₁.1) ∧
      (2 : WithTop ℤ) ≤ v (u.2 - u₀.2 - P * u₁.2))
    (hW : (2 : WithTop ℤ) ≤ v (w.1 - w₀.1 - P * w₁.1) ∧
      (2 : WithTop ℤ) ≤ v (w.2 - w₀.2 - P * w₁.2)) :
    (2 : WithTop ℤ) ≤ v ((u.1 * w.2 - u.2 * w.1) -
      (u₀.1 * w₀.2 - u₀.2 * w₀.1) - P *
        ((u₀.1 * w₁.2 - u₀.2 * w₁.1) + (u₁.1 * w₀.2 - u₁.2 * w₀.1))) := by
  have h₁ := edgeFar_product_expansion v P u.1 w.2 u₀.1 u₁.1 w₀.2 w₁.2 hP
    hu₀.1 hu₁.1 hw₀.2 hw₁.2 hU.1 hW.2
  have h₂ := edgeFar_product_expansion v P u.2 w.1 u₀.2 u₁.2 w₀.1 w₁.1 hP
    hu₀.2 hu₁.2 hw₀.1 hw₁.1 hU.2 hW.1
  have he : (u.1 * w.2 - u.2 * w.1) - (u₀.1 * w₀.2 - u₀.2 * w₀.1) - P *
      ((u₀.1 * w₁.2 - u₀.2 * w₁.1) + (u₁.1 * w₀.2 - u₁.2 * w₀.1)) =
      (u.1 * w.2 - u₀.1 * w₀.2 - P * (u₀.1 * w₁.2 + u₁.1 * w₀.2)) -
        (u.2 * w.1 - u₀.2 * w₀.1 - P * (u₀.2 * w₁.1 + u₁.2 * w₀.1)) := by ring
  rw [he]
  exact v.map_le_sub h₁ h₂

#print axioms edgeFar_product_expansion
#print axioms edgeFar_wedge_expansion

/-- A matrix product retains a valuation bound carried by its left factor
when its right factor is integral. -/
private theorem edgeFar_matrix_mul_bound {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (bound : WithTop ℤ) {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin k) K)
    (hA : ∀ i j, bound ≤ v (A i j)) (hB : ∀ i j, 0 ≤ v (B i j)) :
    ∀ i j, bound ≤ v ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  apply AddValuation.map_le_sum v
  intro t ht
  rw [AddValuation.map_mul]
  exact (hA i t).trans (le_add_of_nonneg_right (hB t j))

/-- The analogous product bound when the right factor carries the error. -/
private theorem edgeFar_matrix_mul_bound_left {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (bound : WithTop ℤ) {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin k) K)
    (hA : ∀ i j, 0 ≤ v (A i j)) (hB : ∀ i j, bound ≤ v (B i j)) :
    ∀ i j, bound ≤ v ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  apply AddValuation.map_le_sum v
  intro t ht
  rw [AddValuation.map_mul]
  simpa only [zero_add] using add_le_add (hA i t) (hB t j)

/-- An approximate inverse with error of valuation two has the same two
digits as the actual inverse of an integral Gauss-unit matrix. -/
private theorem edgeFar_inverse_error {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {n : ℕ}
    (A E : Matrix (Fin n) (Fin n) K) (hunit : IsUnit A.det)
    (hInv : ∀ i j, 0 ≤ v (A⁻¹ i j))
    (hResidual : ∀ i j, (2 : WithTop ℤ) ≤ v ((E * A - 1) i j)) :
    ∀ i j, (2 : WithTop ℤ) ≤ v ((A⁻¹ - E) i j) := by
  have he : A⁻¹ - E = -((E * A - 1) * A⁻¹) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hunit, Matrix.mul_one]
    abel
  intro i j
  rw [he, Matrix.neg_apply, AddValuation.map_neg]
  exact edgeFar_matrix_mul_bound v 2 (E * A - 1) A⁻¹ hResidual hInv i j

/-- The two-digit inverse comparison passes through the actual residual
row and load matrices. This is the projection part of the Schur argument. -/
private theorem edgeFar_projection_error {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {m n k : ℕ}
    (C : Matrix (Fin m) (Fin n) K) (E F : Matrix (Fin n) (Fin n) K)
    (L : Matrix (Fin n) (Fin k) K) (G : Matrix (Fin m) (Fin k) K)
    (hC : ∀ i j, 0 ≤ v (C i j)) (hL : ∀ i j, 0 ≤ v (L i j))
    (hEF : ∀ i j, (2 : WithTop ℤ) ≤ v ((E - F) i j)) :
    ∀ i j, (2 : WithTop ℤ) ≤ v (((G - C * E * L) - (G - C * F * L)) i j) := by
  have he : (G - C * E * L) - (G - C * F * L) = -(C * (E - F) * L) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hLeft := edgeFar_matrix_mul_bound_left v 2 C (E - F) hC hEF
  have hBoth := edgeFar_matrix_mul_bound v 2 (C * (E - F)) L hLeft hL
  intro i j
  rw [he, Matrix.neg_apply, AddValuation.map_neg]
  exact hBoth i j

#print axioms edgeFar_inverse_error
#print axioms edgeFar_projection_error


/-- The usual first-order inverse formula, with its valuation-two error
proved for the actual field matrix rather than a supplied quotient model. -/
private theorem edgeFar_inverse_first {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {n : ℕ} (P : K)
    (A A₀ A₁ E₀ : Matrix (Fin n) (Fin n) K)
    (hP : v P = 1) (hunit : IsUnit A.det) (hLeft : E₀ * A₀ = 1)
    (hE₀ : ∀ i j, 0 ≤ v (E₀ i j)) (hA₁ : ∀ i j, 0 ≤ v (A₁ i j))
    (hInv : ∀ i j, 0 ≤ v (A⁻¹ i j))
    (hDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((A - A₀ - P • A₁) i j)) :
    ∀ i j, (2 : WithTop ℤ) ≤ v ((A⁻¹ - (E₀ - P • (E₀ * A₁ * E₀))) i j) := by
  let K₁ := E₀ * A₁ * E₀
  let E := E₀ - P • K₁
  have hK₁ : ∀ i j, (0 : WithTop ℤ) ≤ v (K₁ i j) :=
    edgeFar_matrix_mul_bound v 0 (E₀ * A₁) E₀
      (edgeFar_matrix_mul_bound v 0 E₀ A₁ hE₀ hA₁) hE₀
  have hE : ∀ i j, (0 : WithTop ℤ) ≤ v (E i j) := by
    intro i j
    change (0 : WithTop ℤ) ≤ v (E₀ i j - P * K₁ i j)
    apply v.map_le_sub (hE₀ i j)
    rw [AddValuation.map_mul, hP]
    exact add_nonneg (by norm_num) (hK₁ i j)
  have hKLeft : K₁ * A₀ = E₀ * A₁ := by
    change (E₀ * A₁ * E₀) * A₀ = E₀ * A₁
    rw [Matrix.mul_assoc, hLeft, Matrix.mul_one]
  have hEq : E * A - 1 =
      E * (A - A₀ - P • A₁) - (P * P) • (K₁ * A₁) := by
    dsimp only [E]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, smul_smul, hLeft, hKLeft]
    abel
  have hError := edgeFar_matrix_mul_bound_left v 2 E (A - A₀ - P • A₁) hE hDigits
  have hKA : ∀ i j, (0 : WithTop ℤ) ≤ v ((K₁ * A₁) i j) :=
    edgeFar_matrix_mul_bound v 0 K₁ A₁ hK₁ hA₁
  have hPP : v (P * P) = 2 := by rw [AddValuation.map_mul, hP]; norm_num
  have hTerm : ∀ i j, (2 : WithTop ℤ) ≤ v (((P * P) • (K₁ * A₁)) i j) := by
    intro i j
    change (2 : WithTop ℤ) ≤ v ((P * P) * ((K₁ * A₁) i j))
    rw [AddValuation.map_mul, hPP]
    exact le_add_of_nonneg_right (hKA i j)
  have hResidual : ∀ i j, (2 : WithTop ℤ) ≤ v ((E * A - 1) i j) := by
    intro i j
    rw [hEq, Matrix.sub_apply]
    exact v.map_le_sub (hError i j) (hTerm i j)
  exact edgeFar_inverse_error v A E hunit hInv hResidual

#print axioms edgeFar_inverse_first
/- Rank's checked P6-CongruenceSupport.lean, transferred unchanged under peer[rank11–13]. -/
private theorem near_matrix_mul_lower {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ι τ κ : Type*} [Fintype τ]
    (A : Matrix ι τ K) (B : Matrix τ κ K) (a b : WithTop ℤ)
    (hA : ∀ i j, a ≤ v (A i j)) (hB : ∀ i j, b ≤ v (B i j)) :
    ∀ i j, a + b ≤ v ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  apply AddValuation.map_le_sum v
  intro k _
  rw [AddValuation.map_mul]
  exact add_le_add (hA i k) (hB k j)

theorem armHigherInverse_congr {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    {m : ℕ} (B B₀ : Matrix (Fin m) (Fin m) K) (q : ℕ)
    (hB : IsUnit B.det) (hB₀ : IsUnit B₀.det)
    (hInv : ∀ i j, 0 ≤ v (B⁻¹ i j)) (hInv₀ : ∀ i j, 0 ≤ v (B₀⁻¹ i j))
    (hCompare : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (B i j - B₀ i j)) :
    ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (B⁻¹ i j - B₀⁻¹ i j) := by
  classical
  have hid : B⁻¹ - B₀⁻¹ = B⁻¹ * (B₀ - B) * B₀⁻¹ := by
    calc
      B⁻¹ - B₀⁻¹ = B⁻¹ * (B₀ * B₀⁻¹) - (B⁻¹ * B) * B₀⁻¹ := by
        rw [Matrix.mul_nonsing_inv B₀ hB₀, Matrix.nonsing_inv_mul B hB]
        simp
      _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hDiff : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v ((B₀ - B) i j) := by
    intro i j
    change ((q : ℤ) : WithTop ℤ) ≤ v (B₀ i j - B i j)
    rw [v.map_sub_swap]
    exact hCompare i j
  have hFirst : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v ((B⁻¹ * (B₀ - B)) i j) := by
    simpa only [zero_add] using
      near_matrix_mul_lower v B⁻¹ (B₀ - B) 0 ((q : ℤ) : WithTop ℤ) hInv hDiff
  have hSecond := near_matrix_mul_lower v (B⁻¹ * (B₀ - B)) B₀⁻¹
    ((q : ℤ) : WithTop ℤ) 0 hFirst hInv₀
  intro i j
  change ((q : ℤ) : WithTop ℤ) ≤ v ((B⁻¹ - B₀⁻¹) i j)
  rw [hid]
  simpa only [add_zero] using hSecond i j

theorem armHigherSchur_congr {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    {m r c : ℕ} (B B₀ : Matrix (Fin m) (Fin m) K)
    (U U₀ : Matrix (Fin m) (Fin c) K) (V V₀ : Matrix (Fin r) (Fin m) K)
    (E E₀ : Matrix (Fin r) (Fin c) K) (q : ℕ)
    (hB : IsUnit B.det) (hB₀ : IsUnit B₀.det)
    (hInv : ∀ i j, 0 ≤ v (B⁻¹ i j)) (hInv₀ : ∀ i j, 0 ≤ v (B₀⁻¹ i j))
    (hU : ∀ i j, 0 ≤ v (U i j)) (hU₀ : ∀ i j, 0 ≤ v (U₀ i j))
    (hV₀ : ∀ i j, 0 ≤ v (V₀ i j))
    (hCompareB : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (B i j - B₀ i j))
    (hCompareU : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (U i j - U₀ i j))
    (hCompareV : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (V i j - V₀ i j))
    (hCompareE : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (E i j - E₀ i j)) :
    ∀ i j, ((q : ℤ) : WithTop ℤ) ≤
      v ((E - V * B⁻¹ * U) i j - (E₀ - V₀ * B₀⁻¹ * U₀) i j) := by
  classical
  have hInvDiff := armHigherInverse_congr v B B₀ q hB hB₀ hInv hInv₀ hCompareB
  let T₀ := (V - V₀) * B⁻¹ * U
  let T₁ := V₀ * (B⁻¹ - B₀⁻¹) * U
  let T₂ := V₀ * B₀⁻¹ * (U - U₀)
  have hFirst : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (T₀ i j) := by
    have hVU : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (((V - V₀) * B⁻¹) i j) := by
      simpa only [add_zero] using near_matrix_mul_lower v (V - V₀) B⁻¹
        ((q : ℤ) : WithTop ℤ) 0 hCompareV hInv
    simpa only [add_zero] using near_matrix_mul_lower v ((V - V₀) * B⁻¹) U
      ((q : ℤ) : WithTop ℤ) 0 hVU hU
  have hSecond : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (T₁ i j) := by
    have hVI : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v ((V₀ * (B⁻¹ - B₀⁻¹)) i j) := by
      simpa only [zero_add] using near_matrix_mul_lower v V₀ (B⁻¹ - B₀⁻¹)
        0 ((q : ℤ) : WithTop ℤ) hV₀ hInvDiff
    simpa only [add_zero] using near_matrix_mul_lower v (V₀ * (B⁻¹ - B₀⁻¹)) U
      ((q : ℤ) : WithTop ℤ) 0 hVI hU
  have hThird : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤ v (T₂ i j) := by
    have hVI : ∀ i j, 0 ≤ v ((V₀ * B₀⁻¹) i j) := by
      simpa only [zero_add] using near_matrix_mul_lower v V₀ B₀⁻¹ 0 0 hV₀ hInv₀
    simpa only [zero_add] using near_matrix_mul_lower v (V₀ * B₀⁻¹) (U - U₀)
      0 ((q : ℤ) : WithTop ℤ) hVI hCompareU
  have hProducts : V * B⁻¹ * U - V₀ * B₀⁻¹ * U₀ = T₀ + T₁ + T₂ := by
    dsimp only [T₀, T₁, T₂]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hProductBound : ∀ i j, ((q : ℤ) : WithTop ℤ) ≤
      v ((V * B⁻¹ * U - V₀ * B₀⁻¹ * U₀) i j) := by
    intro i j
    rw [hProducts, Matrix.add_apply, Matrix.add_apply]
    exact (le_min ((le_min (hFirst i j) (hSecond i j)).trans (v.map_add _ _))
      (hThird i j)).trans (v.map_add _ _)
  have hSchur : (E - V * B⁻¹ * U) - (E₀ - V₀ * B₀⁻¹ * U₀) =
      (E - E₀) - (V * B⁻¹ * U - V₀ * B₀⁻¹ * U₀) := by abel
  intro i j
  change ((q : ℤ) : WithTop ℤ) ≤ v (((E - V * B⁻¹ * U) - (E₀ - V₀ * B₀⁻¹ * U₀)) i j)
  rw [hSchur, Matrix.sub_apply]
  exact v.map_le_sub (hCompareE i j) (hProductBound i j)


#print axioms armHigherInverse_congr
#print axioms armHigherSchur_congr


private theorem edgeFar_matrix_product_expansion {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {m n k : ℕ} (P : K)
    (A A₀ A₁ : Matrix (Fin m) (Fin n) K)
    (B B₀ B₁ : Matrix (Fin n) (Fin k) K)
    (hP : v P = 1)
    (hA₀ : ∀ i j, 0 ≤ v (A₀ i j)) (hA₁ : ∀ i j, 0 ≤ v (A₁ i j))
    (hB₀ : ∀ i j, 0 ≤ v (B₀ i j)) (hB₁ : ∀ i j, 0 ≤ v (B₁ i j))
    (hA : ∀ i j, (2 : WithTop ℤ) ≤ v ((A - A₀ - P • A₁) i j))
    (hB : ∀ i j, (2 : WithTop ℤ) ≤ v ((B - B₀ - P • B₁) i j)) :
    ∀ i j, (2 : WithTop ℤ) ≤
      v ((A * B - A₀ * B₀ - P • (A₀ * B₁ + A₁ * B₀)) i j) := by
  intro i j
  have hsum : (2 : WithTop ℤ) ≤ v (∑ t : Fin n,
      (A i t * B t j - A₀ i t * B₀ t j -
        P * (A₀ i t * B₁ t j + A₁ i t * B₀ t j))) := by
    apply AddValuation.map_le_sum v
    intro t _
    exact edgeFar_product_expansion v P (A i t) (B t j)
      (A₀ i t) (A₁ i t) (B₀ t j) (B₁ t j) hP
      (hA₀ i t) (hA₁ i t) (hB₀ t j) (hB₁ t j) (hA i t) (hB t j)
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.mul_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- Raw two-digit comparisons pass through the actual pivot inverse and
residual row projection, with the explicit first-order Schur coefficients. -/
theorem armHigherProjection_digits {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {m n k : ℕ} (P : K)
    (A A₀ A₁ E₀ : Matrix (Fin n) (Fin n) K)
    (C C₀ C₁ : Matrix (Fin m) (Fin n) K)
    (L L₀ L₁ : Matrix (Fin n) (Fin k) K)
    (G G₀ G₁ : Matrix (Fin m) (Fin k) K)
    (hP : v P = 1) (hunit : IsUnit A.det) (hLeft : E₀ * A₀ = 1)
    (hE₀ : ∀ i j, 0 ≤ v (E₀ i j)) (hA₁ : ∀ i j, 0 ≤ v (A₁ i j))
    (hInv : ∀ i j, 0 ≤ v (A⁻¹ i j))
    (hC₀ : ∀ i j, 0 ≤ v (C₀ i j)) (hC₁ : ∀ i j, 0 ≤ v (C₁ i j))
    (hL₀ : ∀ i j, 0 ≤ v (L₀ i j)) (hL₁ : ∀ i j, 0 ≤ v (L₁ i j))
    (hADigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((A - A₀ - P • A₁) i j))
    (hCDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((C - C₀ - P • C₁) i j))
    (hLDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((L - L₀ - P • L₁) i j))
    (hGDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((G - G₀ - P • G₁) i j)) :
    ∀ i j, (2 : WithTop ℤ) ≤ v (((G - C * A⁻¹ * L) -
      (G₀ - C₀ * E₀ * L₀) - P •
      (G₁ - C₁ * E₀ * L₀ - C₀ * (E₀ * L₁ - E₀ * A₁ * E₀ * L₀))) i j) := by
  let E₁ := -(E₀ * A₁ * E₀)
  have hE₁ : ∀ i j, 0 ≤ v (E₁ i j) := by
    intro i j
    change 0 ≤ v (-((E₀ * A₁ * E₀) i j))
    rw [AddValuation.map_neg]
    exact edgeFar_matrix_mul_bound v 0 (E₀ * A₁) E₀
      (edgeFar_matrix_mul_bound v 0 E₀ A₁ hE₀ hA₁) hE₀ i j
  have hEDigits : ∀ i j, (2 : WithTop ℤ) ≤
      v ((A⁻¹ - E₀ - P • E₁) i j) := by
    have hh := edgeFar_inverse_first v P A A₀ A₁ E₀ hP hunit hLeft hE₀ hA₁ hInv hADigits
    have he : A⁻¹ - E₀ - P • E₁ =
        A⁻¹ - (E₀ - P • (E₀ * A₁ * E₀)) := by
      dsimp only [E₁]
      rw [smul_neg]
      abel
    rw [he]
    exact hh
  have hCE := edgeFar_matrix_product_expansion v P C C₀ C₁ A⁻¹ E₀ E₁
    hP hC₀ hC₁ hE₀ hE₁ hCDigits hEDigits
  have hCE₀ : ∀ i j, 0 ≤ v ((C₀ * E₀) i j) :=
    edgeFar_matrix_mul_bound v 0 C₀ E₀ hC₀ hE₀
  have hCE₁ : ∀ i j, 0 ≤ v ((C₀ * E₁ + C₁ * E₀) i j) := by
    intro i j
    exact (le_min (edgeFar_matrix_mul_bound v 0 C₀ E₁ hC₀ hE₁ i j)
      (edgeFar_matrix_mul_bound v 0 C₁ E₀ hC₁ hE₀ i j)).trans (v.map_add _ _)
  have hCEL := edgeFar_matrix_product_expansion v P (C * A⁻¹) (C₀ * E₀)
    (C₀ * E₁ + C₁ * E₀) L L₀ L₁ hP hCE₀ hCE₁ hL₀ hL₁ hCE hLDigits
  have hEq : (G - C * A⁻¹ * L) - (G₀ - C₀ * E₀ * L₀) - P •
      (G₁ - C₁ * E₀ * L₀ - C₀ * (E₀ * L₁ - E₀ * A₁ * E₀ * L₀)) =
      (G - G₀ - P • G₁) - (C * A⁻¹ * L - C₀ * E₀ * L₀ -
        P • (C₀ * E₀ * L₁ + (C₀ * E₁ + C₁ * E₀) * L₀)) := by
    dsimp only [E₁]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, smul_add, smul_sub, smul_neg]
    abel
  intro i j
  rw [hEq, Matrix.sub_apply]
  exact v.map_le_sub (hGDigits i j) (hCEL i j)

#print axioms armHigherProjection_digits

open scoped Matrix

private abbrev edgeFarIntegerRing {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) := v.toValuation.valuationSubring

private theorem edgeFarInteger_mem {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : K) :
    x ∈ edgeFarIntegerRing v ↔ 0 ≤ v x := Iff.rfl

private theorem edgeFarResidue_zero_iff {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : edgeFarIntegerRing v) :
    IsLocalRing.residue (edgeFarIntegerRing v) x = 0 ↔
      (1 : WithTop ℤ) ≤ v (x : K) := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change (0 : WithTop ℤ) < v (x : K) ↔ (1 : WithTop ℤ) ≤ v (x : K)
  by_cases ht : v (x : K) = ⊤
  · simp [ht]
  · lift v (x : K) to ℤ using ht with z hz
    norm_cast

private theorem edgeFarResidue_charP {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hp : p.Prime)
    (hP : v (p : K) = 1) :
    CharP (IsLocalRing.ResidueField (edgeFarIntegerRing v)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  have hzero : IsLocalRing.residue (edgeFarIntegerRing v)
      (p : edgeFarIntegerRing v) = 0 := by
    apply (edgeFarResidue_zero_iff v _).mpr
    change (1 : WithTop ℤ) ≤ v (p : K)
    rw [hP]
  simpa only [map_natCast] using hzero

#print axioms edgeFarResidue_zero_iff
#print axioms edgeFarResidue_charP
/-- Complete-residue cross corrections act by a scalar on both projected
components. The skew sum is the existing residue cancellation theorem. -/
theorem armHigherOffResidue_projection_scalar {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] (hp : 3 ≤ p)
    (w : ZMod p) (orientation : ZMod p → Bool)
    (U : Matrix (Fin 2) (Fin 2) k) (G : Matrix (Fin 1) (Fin 2) k) :
    let z := ZMod.castHom (dvd_refl p) k
    let J : Matrix (Fin 2) (Fin 2) k := !![0, 1; -1, 0]
    ∃ a : k, (∑ r : ZMod p, ((z r - z w)⁻¹ : k) •
      (G * J * (if orientation r then U.transpose else U))) = a • G := by
  classical
  dsimp only
  obtain ⟨a, ha⟩ := translatedLownerOffResidue_scalar hp w orientation U
  refine ⟨-a, ?_⟩
  have hsum : (∑ r : ZMod p,
      ((ZMod.castHom (dvd_refl p) k r - ZMod.castHom (dvd_refl p) k w)⁻¹ : k) •
        (G * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k) * (if orientation r then U.transpose else U))) =
      G * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k) *
        (∑ r : ZMod p,
          ((ZMod.castHom (dvd_refl p) k r - ZMod.castHom (dvd_refl p) k w)⁻¹ : k) •
            (if orientation r then U.transpose else U)) := by
    simp only [Matrix.mul_sum, Matrix.mul_smul]
  rw [hsum, ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

#print axioms armHigherOffResidue_projection_scalar
set_option backward.isDefEq.respectTransparency false in
/-- The complete-residue scalar action lifts to a valuation-one error in
characteristic zero. All entries and weights are actual integral elements. -/
private theorem edgeFarOffResidue_projection_lift {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (hP : v (p : K) = 1) (hp : 3 ≤ p)
    (w : ZMod p) (orientation : ZMod p → Bool)
    (U : Matrix (Fin 2) (Fin 2) (edgeFarIntegerRing v))
    (G : Matrix (Fin 1) (Fin 2) (edgeFarIntegerRing v))
    (c : ZMod p → edgeFarIntegerRing v)
    (hc : ∀ r, IsLocalRing.residue (edgeFarIntegerRing v) (c r) =
      ((r.val : IsLocalRing.ResidueField (edgeFarIntegerRing v)) - (w.val : IsLocalRing.ResidueField (edgeFarIntegerRing v)))⁻¹) :
    ∃ a : edgeFarIntegerRing v, ∀ i j,
      (1 : WithTop ℤ) ≤ v ((((∑ r : ZMod p, c r •
        (G * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (edgeFarIntegerRing v)) * (if orientation r then U.transpose else U))) - a • G) i j :
          edgeFarIntegerRing v) : K) := by
  classical
  letI := edgeFarResidue_charP v p (Fact.out : p.Prime) hP
  let q := IsLocalRing.residue (edgeFarIntegerRing v)
  let UU : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField (edgeFarIntegerRing v)) :=
    fun i j => q (U i j)
  let GG : Matrix (Fin 1) (Fin 2) (IsLocalRing.ResidueField (edgeFarIntegerRing v)) :=
    fun i j => q (G i j)
  obtain ⟨a, ha⟩ := armHigherOffResidue_projection_scalar hp w orientation UU GG
  obtain ⟨a', ha'⟩ := IsLocalRing.residue_surjective a
  refine ⟨a', ?_⟩
  intro i j
  apply (edgeFarResidue_zero_iff v _).mp
  have hentry (r : ZMod p) (ii : Fin 1) (jj : Fin 2) :
      q ((c r • (G * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (edgeFarIntegerRing v)) *
        (if orientation r then U.transpose else U))) ii jj) =
      (((ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (edgeFarIntegerRing v)) r -
         ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (edgeFarIntegerRing v)) w)⁻¹) •
        (GG * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField (edgeFarIntegerRing v))) *
          (if orientation r then UU.transpose else UU))) ii jj := by
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    cases ho : orientation r <;> fin_cases ii <;> fin_cases jj <;>
      simp [q, UU, GG, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, ho, hc] <;>
      (try simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]) <;> ring
  change q ((∑ r : ZMod p, c r •
      (G * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (edgeFarIntegerRing v)) *
        (if orientation r then U.transpose else U))) i j - a' * G i j) = 0
  rw [map_sub, map_mul, ha', sub_eq_zero, Matrix.sum_apply, map_sum]
  simp_rw [hentry]
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, GG] using
    congrArg (fun M => M i j) ha

#print axioms edgeFarOffResidue_projection_lift
private theorem edgeFar_div_bound {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P a : K) (q : ℤ)
    (hP : v P = 1) (ha : ((q + 1 : ℤ) : WithTop ℤ) ≤ v a) :
    (q : WithTop ℤ) ≤ v (a / P) := by
  by_cases hz : a = 0
  · simp [hz]
  · have hfin : v a ≠ ⊤ := (v.ne_top_iff).mpr hz
    lift v a to ℤ using hfin with t ht
    rw [AddValuation.map_div, hP, ← ht]
    norm_cast at ha ⊢
    omega

/-- Boundary first coefficients are defined from the native field value;
leading congruence alone proves their integrality. -/
private theorem edgeFar_firstCoefficient_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P a a₀ : K)
    (hP : v P = 1) (ha : (1 : WithTop ℤ) ≤ v (a - a₀)) :
    0 ≤ v ((a - a₀) / P) := by
  exact edgeFar_div_bound v P (a - a₀) 0 hP (by simpa using ha)

/-- At a typed good residue, the first native coefficient agrees modulo
P with the ideal first digit, as a consequence of the raw two-digit comparison. -/
private theorem edgeFar_firstCoefficient_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P a a₀ a₁ : K)
    (hP : v P = 1) (ha : (2 : WithTop ℤ) ≤ v (a - a₀ - P * a₁)) :
    (1 : WithTop ℤ) ≤ v ((a - a₀) / P - a₁) := by
  have hne : P ≠ 0 := by
    intro hz
    simp [hz] at hP
  have he : (a - a₀) / P - a₁ = (a - a₀ - P * a₁) / P := by
    field_simp [hne]
    <;> ring
  rw [he]
  exact edgeFar_div_bound v P (a - a₀ - P * a₁) 1 hP (by simpa using ha)

#print axioms edgeFar_firstCoefficient_integral
#print axioms edgeFar_firstCoefficient_congr
/-- Adjugate numerators are precisely the denominator-cleared local
projection coefficients used by A2. -/
private theorem edgeFar_adjugate_projection {K : Type*} [Field K] {n : ℕ}
    (A A₁ : Matrix (Fin n) (Fin n) K) (c₀ c₁ l₀ l₁ : Fin n → K)
    (g₀ g₁ : K) (hd : A.det ≠ 0) :
    let d := A.det
    let J := A.adjugate
    let U₀ := J *ᵥ l₀
    let U₁ := J *ᵥ (d • l₁ - A₁ *ᵥ U₀)
    (g₀*d^2 - (c₀ ⬝ᵥ U₀)*d = d^2*(g₀ - c₀ ⬝ᵥ (A⁻¹ *ᵥ l₀))) ∧
    (g₁*d^2 - (c₀ ⬝ᵥ U₁) - (c₁ ⬝ᵥ U₀)*d =
      d^2*(g₁ - c₁ ⬝ᵥ (A⁻¹ *ᵥ l₀) -
        c₀ ⬝ᵥ (A⁻¹ *ᵥ l₁ - A⁻¹ *ᵥ (A₁ *ᵥ (A⁻¹ *ᵥ l₀))))) := by
  dsimp only
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_sub, dotProduct_smul, dotProduct_sub,
    smul_eq_mul]
  constructor <;> field_simp [hd] <;> ring

#print axioms edgeFar_adjugate_projection
theorem armHigherAmbient_displacement {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) (hSupport : armHigherStructuredSupport D)
    (w t : ℕ) :
    ((t : K)-(w : K)) * armHigherBorderedAmbient D M n p Q z w t =
      (p : K) * ((p : K)^armHigherOrder D *
        ((armHigherNativePrefix D M n false t : K) -
          (armHigherNativePrefix D M n false w : K))) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport]
  by_cases hwt : w = t
  · subst t
    simp
  · rw [if_neg hwt]
    have hd : (t : K) - (w : K) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      exact hwt (Nat.cast_inj.mp he).symm
    push_cast
    rw [pow_succ]
    field_simp [hd]
    <;> ring

#print axioms armHigherAmbient_displacement

private def edgeFarAugment {K : Type*} [Field K] (A : ℕ → ℕ → K)
    (row col : ℕ × Bool) : K :=
  match row.2, col.2 with
  | false, false => A row.1 col.1
  | true, true => 0
  | _, _ => if row.1 = col.1 then 1 else 0

private def edgeFarLoad {K : Type*} [Field K] (F : ℕ → K)
    (node : ℕ × Bool) (k : Fin 2) : K :=
  if node.2 then 0 else if k = 0 then 1 else F node.1

private theorem edgeFarAugment_displacement {K : Type*} [Field K]
    (A : ℕ → ℕ → K) (F : ℕ → K) (P : K)
    (hA : ∀ (w t : ℕ), ((t : K)-(w : K))*A w t = P*(F t-F w))
    (row col : ℕ × Bool) :
    ((col.1 : K)-(row.1 : K))*edgeFarAugment A row col =
      P*(edgeFarLoad F row 0*edgeFarLoad F col 1 -
        edgeFarLoad F row 1*edgeFarLoad F col 0) := by
  rcases row with ⟨w, br⟩
  rcases col with ⟨t, bc⟩
  cases br <;> cases bc
  · simpa [edgeFarAugment, edgeFarLoad] using hA w t
  · by_cases h : w = t <;> simp [edgeFarAugment, edgeFarLoad, h]
  · by_cases h : w = t <;> simp [edgeFarAugment, edgeFarLoad, h]
  · simp [edgeFarAugment, edgeFarLoad]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarAugment_matrixDisplacement {K : Type*} [Field K]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : ℕ → ℕ → K) (F : ℕ → K) (P : K)
    (hA : ∀ (w t : ℕ), ((t : K)-(w : K))*A w t = P*(F t-F w))
    (row : I → ℕ × Bool) (col : J → ℕ × Bool) :
    let M : Matrix I J K := fun i j => edgeFarAugment A (row i) (col j)
    let R : Matrix I I K := Matrix.diagonal (fun i => ((row i).1 : K))
    let C : Matrix J J K := Matrix.diagonal (fun j => ((col j).1 : K))
    let U : Matrix I (Fin 2) K := fun i k => edgeFarLoad F (row i) k
    let V : Matrix (Fin 2) J K := fun k j => edgeFarLoad F (col j) k
    M*C-R*M = U*(!![0,P;-P,0] : Matrix (Fin 2) (Fin 2) K)*V := by
  dsimp only
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hh := edgeFarAugment_displacement A F P hA (row i) (col j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply]
  simp
  linear_combination hh

#print axioms edgeFarAugment_displacement
#print axioms edgeFarAugment_matrixDisplacement
private noncomputable def edgeFarLeftProjection {K : Type*} [Field K]
    (A : ℕ → ℕ → K) (F : ℕ → K) (pr pc : List ℕ) (rr : List (ℕ × Bool)) :
    Matrix (Fin rr.length) (Fin 2) K :=
  let C : Matrix (Fin rr.length) (Fin pr.length) K :=
    fun i j => edgeFarAugment A (rr.getD i.val (0,false)) (pc.getD j.val 0,false)
  let U₀ : Matrix (Fin pr.length) (Fin 2) K :=
    fun i k => edgeFarLoad F (pr.getD i.val 0,false) k
  let U₁ : Matrix (Fin rr.length) (Fin 2) K :=
    fun i k => edgeFarLoad F (rr.getD i.val (0,false)) k
  U₁-C*(translatedLownerPivotBlock A pr pc)⁻¹*U₀

private noncomputable def edgeFarRightProjection {K : Type*} [Field K]
    (A : ℕ → ℕ → K) (F : ℕ → K) (pr pc : List ℕ) (rr rc : List (ℕ × Bool)) :
    Matrix (Fin 2) (Fin rr.length) K :=
  let B : Matrix (Fin pr.length) (Fin rr.length) K :=
    fun i j => edgeFarAugment A (pr.getD i.val 0,false) (rc.getD j.val (0,false))
  let V₀ : Matrix (Fin 2) (Fin pr.length) K :=
    fun k j => edgeFarLoad F (pc.getD j.val 0,false) k
  let V₁ : Matrix (Fin 2) (Fin rr.length) K :=
    fun k j => edgeFarLoad F (rc.getD j.val (0,false)) k
  V₁-V₀*(translatedLownerPivotBlock A pr pc)⁻¹*B

set_option backward.isDefEq.respectTransparency false in
/-- Actual unit-bordered Schur entries satisfy the projected rank-two
numerator identity, including all four ordinary/border role combinations. -/
private theorem edgeFarSchur_displacement {K : Type*} [Field K]
    (A : ℕ → ℕ → K) (F : ℕ → K) (P : K)
    (hA : ∀ (w t : ℕ), ((t : K)-(w : K))*A w t = P*(F t-F w))
    (pr pc : List ℕ) (rr rc : List (ℕ × Bool))
    (hunit : IsUnit (translatedLownerPivotBlock A pr pc).det)
    (i j : Fin rr.length) :
    (((rc.getD j.val (0,false)).1 : K)-((rr.getD i.val (0,false)).1 : K))*
        translatedLownerSchur A pr pc rr rc i j =
      P*(edgeFarLeftProjection A F pr pc rr i 0 * edgeFarRightProjection A F pr pc rr rc 1 j -
        edgeFarLeftProjection A F pr pc rr i 1 * edgeFarRightProjection A F pr pc rr rc 0 j) := by
  classical
  let rp : Fin pr.length → ℕ × Bool := fun i => (pr.getD i.val 0,false)
  let cp : Fin pr.length → ℕ × Bool := fun i => (pc.getD i.val 0,false)
  let row : Fin rr.length → ℕ × Bool := fun i => rr.getD i.val (0,false)
  let col : Fin rr.length → ℕ × Bool := fun j => rc.getD j.val (0,false)
  let AA : Matrix (Fin pr.length) (Fin pr.length) K := fun i j => edgeFarAugment A (rp i) (cp j)
  let BB : Matrix (Fin pr.length) (Fin rr.length) K := fun i j => edgeFarAugment A (rp i) (col j)
  let CC : Matrix (Fin rr.length) (Fin pr.length) K := fun i j => edgeFarAugment A (row i) (cp j)
  let DD : Matrix (Fin rr.length) (Fin rr.length) K := fun i j => edgeFarAugment A (row i) (col j)
  let W : Matrix (Fin 2) (Fin 2) K := !![0,P;-P,0]
  let U0 : Matrix (Fin pr.length) (Fin 2) K := fun i k => edgeFarLoad F (rp i) k
  let U1 : Matrix (Fin rr.length) (Fin 2) K := fun i k => edgeFarLoad F (row i) k
  let V0 : Matrix (Fin 2) (Fin pr.length) K := fun k j => edgeFarLoad F (cp j) k
  let V1 : Matrix (Fin 2) (Fin rr.length) K := fun k j => edgeFarLoad F (col j) k
  have hunit' : IsUnit AA.det := hunit
  have h := translatedLownerSchur_displacement AA AA⁻¹
    (Matrix.diagonal (fun i => ((rp i).1 : K)))
    (Matrix.diagonal (fun j => ((cp j).1 : K))) BB CC DD
    (Matrix.diagonal (fun i => ((row i).1 : K)))
    (Matrix.diagonal (fun j => ((col j).1 : K)))
    U0 U1 V0 V1 W
    (Matrix.nonsing_inv_mul AA hunit') (Matrix.mul_nonsing_inv AA hunit')
    (edgeFarAugment_matrixDisplacement A F P hA rp cp)
    (edgeFarAugment_matrixDisplacement A F P hA rp col)
    (edgeFarAugment_matrixDisplacement A F P hA row cp)
    (edgeFarAugment_matrixDisplacement A F P hA row col)
  have hh := congrArg (fun M => M i j) h
  have hAA : AA = translatedLownerPivotBlock A pr pc := rfl
  have hCC : CC = Matrix.of (fun i j =>
      if (rr.getD i.val (0,false)).2 then
        (if (rr.getD i.val (0,false)).1 = pc.getD j.val 0 then 1 else 0)
      else A (rr.getD i.val (0,false)).1 (pc.getD j.val 0)) := by
    ext i j
    simp only [CC,row,cp,edgeFarAugment,Matrix.of_apply]
    cases hr : (rr.getD i.val (0,false)).2 <;> rfl
  have hBB : BB = Matrix.of (fun i j =>
      if (rc.getD j.val (0,false)).2 then
        (if pr.getD i.val 0 = (rc.getD j.val (0,false)).1 then 1 else 0)
      else A (pr.getD i.val 0) (rc.getD j.val (0,false)).1) := by
    ext i j
    simp only [BB,rp,col,edgeFarAugment,Matrix.of_apply]
    cases hc : (rc.getD j.val (0,false)).2 <;> rfl
  have hDD0 : DD = Matrix.of (fun i j =>
      match (rr.getD i.val (0,false)).2, (rc.getD j.val (0,false)).2 with
      | false,false => A (rr.getD i.val (0,false)).1 (rc.getD j.val (0,false)).1
      | true,false | false,true => if (rr.getD i.val (0,false)).1 =
          (rc.getD j.val (0,false)).1 then 1 else 0
      | true,true => 0) := by
    ext i j
    simp only [DD,row,col,edgeFarAugment,Matrix.of_apply]
    cases hr : (rr.getD i.val (0,false)).2 <;>
      cases hc : (rc.getD j.val (0,false)).2 <;> rfl
  have hDD : DD-CC*AA⁻¹*BB = translatedLownerSchur A pr pc rr rc := by
    rw [hDD0,hCC,hBB,hAA]
    rfl
  rw [hDD, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  change translatedLownerSchur A pr pc rr rc i j * ((col j).1 : K) -
      ((row i).1 : K) * translatedLownerSchur A pr pc rr rc i j = _ at hh
  change (((col j).1 : K)-((row i).1 : K))*translatedLownerSchur A pr pc rr rc i j = _
  have hprojL : U1-CC*AA⁻¹*U0 = edgeFarLeftProjection A F pr pc rr := rfl
  have hprojR : V1-V0*AA⁻¹*BB = edgeFarRightProjection A F pr pc rr rc := rfl
  rw [hprojL,hprojR] at hh
  simp [Matrix.mul_apply, Fin.sum_univ_two,W] at hh
  linear_combination hh

#print axioms edgeFarSchur_displacement
theorem armHigherPrefix_leading_residue (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (derivative : Bool)
    (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hr0 : 0 ≤ r) (hr1 : r < x) (hr'0 : 0 ≤ r') (hr'1 : r' < x) :
    armHigherPrefixDigit D M u x r period false derivative =
      armHigherPrefixDigit D M u x r' period false derivative := by
  exact armHigherFoldLeadingPrefix_const D M hSupport u x r r' hx hr0 hr1 hr'0 hr'1 period derivative

#print axioms armHigherPrefix_leading_residue
private theorem edgeFarPivot_even_of_square (Q : ArmHigherPivotShape) (b : Bool)
    (hSquare : (armHigherPivotPeriods Q b).2.length =
      (armHigherPivotPeriods Q b).1.length) :
    ∃ m : ℕ, Q.alternatingPeriods = 2*m := by
  let tail := (List.range Q.alternatingPeriods).map (Q.principalPeriods + ·)
  let f := fun j => armHigherRowParity j b
  have hpart (xs : List ℕ) :
      (xs.filter f).length + (xs.filter fun j => !(f j)).length = xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => cases hf : f a <;> simp [List.filter_cons, hf, ih] <;> omega
  have hh := hpart tail
  have hlen : tail.length = Q.alternatingPeriods := by simp [tail]
  simp only [armHigherPivotPeriods,List.length_append,List.length_range] at hSquare
  change Q.principalPeriods + (tail.filter fun j => !(f j)).length =
    Q.principalPeriods + (tail.filter f).length at hSquare
  refine ⟨(tail.filter f).length, ?_⟩
  omega

/-- Any balanced shape has the existing complete-residue native indexing;
shape kind and probe degree do not affect its physical pivot labels. -/
private noncomputable def edgeFarNativeIndex (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods = 2*m)
    (isRow : Bool) (hp : 0 < p) (hpodd : p%2 = 1) :
    Fin p × Fin (Q.principalPeriods+m) ≃
      Fin (armHigherBorderedPivotLabels M n p Q isRow).length := by
  rcases Q with ⟨kind,κ,alt,probe⟩
  dsimp only at hEven
  subst alt
  have hnodup : ((⟨0,κ,2*m,(n+armModeMoveAt M n 1)%2 == 0,0⟩ :
      TranslatedLownerPivot).labels p isRow).Nodup := by
    simpa only [armHigherBorderedPivotLabels,armHigherNativePivot,
      TranslatedLownerPivot.labels] using
      armHigherBorderedPivotLabels_nodup M n p ⟨kind,κ,2*m,probe⟩ isRow
  exact armHigherFoldNative_indexEquiv κ m p ((n+armModeMoveAt M n 1)%2 == 0)
    isRow hp hpodd hnodup

private theorem edgeFarNativeIndex_getD (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods = 2*m)
    (isRow : Bool) (hp : 0 < p) (hpodd : p%2 = 1)
    (a : Fin p × Fin (Q.principalPeriods+m)) :
    (armHigherBorderedPivotLabels M n p Q isRow).getD
      (edgeFarNativeIndex M n p Q m hEven isRow hp hpodd a).val 0 =
      armHigherFoldResidueNode Q.principalPeriods m p
        ((n+armModeMoveAt M n 1)%2 == 0) isRow (a.2,a.1) := by
  rcases Q with ⟨kind,κ,alt,probe⟩
  dsimp only at hEven
  subst alt
  exact armHigherFoldNative_indexEquiv_getD κ m p ((n+armModeMoveAt M n 1)%2 == 0)
    isRow hp hpodd _ a

private theorem edgeFarGram_transpose {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (R C : Matrix (Fin n) (Fin 2) K) :
    R.transpose*A.transpose⁻¹*C = (C.transpose*A⁻¹*R).transpose := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

#print axioms edgeFarPivot_even_of_square
#print axioms edgeFarNativeIndex_getD
#print axioms edgeFarGram_transpose
private theorem edgeFarBlockInverse_left {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (B : ρ → Matrix (Fin n) (Fin n) K) (hB : ∀ r, IsUnit (B r).det) :
    Matrix.blockDiagonal (fun r => (B r)⁻¹) * Matrix.blockDiagonal B = 1 := by
  rw [← Matrix.blockDiagonal_mul]
  have he : (fun r => (B r)⁻¹ * B r) = (1 : ρ → Matrix (Fin n) (Fin n) K) := by
    funext r
    exact Matrix.nonsing_inv_mul (B r) (hB r)
  rw [he,Matrix.blockDiagonal_one]

private theorem edgeFarBlockInverse_right {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (B : ρ → Matrix (Fin n) (Fin n) K) (hB : ∀ r, IsUnit (B r).det) :
    Matrix.blockDiagonal B * Matrix.blockDiagonal (fun r => (B r)⁻¹) = 1 := by
  rw [← Matrix.blockDiagonal_mul]
  have he : (fun r => B r * (B r)⁻¹) = (1 : ρ → Matrix (Fin n) (Fin n) K) := by
    funext r
    exact Matrix.mul_nonsing_inv (B r) (hB r)
  rw [he,Matrix.blockDiagonal_one]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_mul_blockDiagonal {K : Type*} [Field K]
    {ρ I : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (A : Matrix I (Fin n × ρ) K) (B : ρ → Matrix (Fin n) (Fin n) K)
    (i : I) (j : Fin n) (r : ρ) :
    (A*Matrix.blockDiagonal B) i (j,r) = ∑ t : Fin n, A i (t,r)*B r t j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_blockDiagonal_mul {K : Type*} [Field K]
    {ρ J : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (A : ρ → Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n × ρ) J K)
    (i : Fin n) (r : ρ) (j : J) :
    (Matrix.blockDiagonal A*B) (i,r) j = ∑ t : Fin n, A r i t*B (t,r) j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

/-- Each off-residue contribution factors through the projected leading
row and the corresponding two-by-two Gram block. -/
private theorem edgeFar_crossCorrection_factor {K : Type*} [Field K] {n : ℕ}
    (c : K) (g : Matrix (Fin 1) (Fin 2) K)
    (C : Matrix (Fin 1) (Fin n) K) (E E' : Matrix (Fin n) (Fin n) K)
    (L R R' : Matrix (Fin n) (Fin 2) K) (J : Matrix (Fin 2) (Fin 2) K) :
    (c • (g*J*R.transpose) - C*E*(c • (L*J*R.transpose)))*E'*R' =
      c • ((g-C*E*L)*J*(R.transpose*E'*R')) := by
  simp only [Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, smul_sub]

#print axioms edgeFarBlockInverse_left
#print axioms edgeFarBlockInverse_right
#print axioms edgeFar_mul_blockDiagonal
#print axioms edgeFar_blockDiagonal_mul
#print axioms edgeFar_crossCorrection_factor
theorem armHigherBorderedType_period (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape)
    (side : Bool) (label : ℕ × Bool)
    (a : Fin (if side then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1
      else (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2).length)
    (ha : armHigherBorderedTypeIndex D M n deleted p Q side label = some a)
    (hp : 0 < p) :
    label.1 / p = ((if side then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1
      else (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2).get a).period := by
  let ts := if side then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1
    else (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2
  let T := ts.get a
  have hs := (armHigherBorderedTypeIndex_spec D M n deleted p Q side label a ha).2
  change (label.1 : ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p T at hs
  obtain ⟨ω,hω0,hωp,_,_,_,hw⟩ := (armHigher_type_labels_mem M n p T _).mp hs
  have hω : ((ω.toNat : ℕ) : ℤ) = ω := Int.toNat_of_nonneg hω0
  have hωlt : ω.toNat < p := by omega
  have hwcast : (label.1 : ℤ) = ((T.period*p+ω.toNat : ℕ) : ℤ) := by
    push_cast
    nlinarith only [hw,hω]
  have hnode : label.1 = T.period*p+ω.toNat := by exact_mod_cast hwcast
  change label.1/p = T.period
  rw [hnode,Nat.add_comm _ ω.toNat,Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt hωlt,zero_add]

#print axioms armHigherBorderedType_period
/-- Actual global row generators after the native unit-bordered Schur projection. -/
noncomputable def armHigherBorderedProjectedRow {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K) :
    Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length) (Fin 2) K :=
  edgeFarLeftProjection (armHigherBorderedAmbient D M n p Q z)
    (fun w => (p : K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K))
    (armHigherBorderedPivotLabels M n p Q true) (armHigherBorderedPivotLabels M n p Q false)
    (armHigherBorderedLabels D M n deleted p Q true)

/-- Actual global column generators after the native unit-bordered Schur projection. -/
noncomputable def armHigherBorderedProjectedCol {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K) :
    Matrix (Fin 2) (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
  edgeFarRightProjection (armHigherBorderedAmbient D M n p Q z)
    (fun w => (p : K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K))
    (armHigherBorderedPivotLabels M n p Q true) (armHigherBorderedPivotLabels M n p Q false)
    (armHigherBorderedLabels D M n deleted p Q true) (armHigherBorderedLabels D M n deleted p Q false)

theorem armHigherBordered_displacement {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (hSupport : armHigherStructuredSupport D)
    (hunit : IsUnit (armHigherBorderedPivotMatrix D M n p Q z).det)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) :
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
    let R := armHigherBorderedProjectedRow D M n deleted p Q z
    let C := armHigherBorderedProjectedCol D M n deleted p Q z
    ((wc:K)-(wr:K))*armHigherBorderedMatrix D M n deleted p Q z i j =
      (p:K)*(R i 0*C 1 j-R i 1*C 0 j) := by
  apply edgeFarSchur_displacement
    (armHigherBorderedAmbient D M n p Q z)
    (fun w => (p : K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K))
    (p : K) ?_ _ _ _ _ hunit i j
  intro w t
  simpa only [mul_sub] using armHigherAmbient_displacement D M n p Q z hSupport w t

#print axioms armHigherBordered_displacement

private theorem edgeFar_integral_of_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (a b : K)
    (ha : 0 ≤ v a) (hab : (1 : WithTop ℤ) ≤ v (a-b)) : 0 ≤ v b := by
  have he : b=a-(a-b) := by ring
  rw [he]
  exact v.map_le_sub ha ((by norm_num : (0 : WithTop ℤ) ≤ 1).trans hab)

private theorem edgeFarBlockUnits_of_det {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (B : ρ → Matrix (Fin n) (Fin n) K) (hB : ∀ r i j, 0 ≤ v (B r i j))
    (hdet : v (Matrix.blockDiagonal B).det=0) : ∀ r, v (B r).det=0 := by
  classical
  have hD (r : ρ) : 0 ≤ v (B r).det := v_det_nonneg (v := v) (B r) (hB r)
  have hprod (s : Finset ρ) : 0 ≤ v (s.prod fun r => (B r).det) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      rw [Finset.prod_insert hr,AddValuation.map_mul]
      exact add_nonneg (hD r) ih
  intro r
  rw [Matrix.det_blockDiagonal] at hdet
  have he := Finset.prod_erase_mul (s := Finset.univ) (fun a => (B a).det) (Finset.mem_univ r)
  rw [← he,AddValuation.map_mul] at hdet
  have hle : v (B r).det ≤
      v ((Finset.univ.erase r).prod fun a => (B a).det)+v (B r).det :=
    le_add_of_nonneg_left (hprod (Finset.univ.erase r))
  exact le_antisymm (hle.trans_eq hdet) (hD r)

private theorem edgeFarBlockUnits_of_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (A : Matrix (Fin n × ρ) (Fin n × ρ) K)
    (B : ρ → Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, 0 ≤ v (A i j))
    (hDiff : ∀ i j, (1 : WithTop ℤ) ≤ v (A i j-Matrix.blockDiagonal B i j))
    (hUnit : v A.det=0) : ∀ r, v (B r).det=0 := by
  have hB (r : ρ) (i j : Fin n) : 0 ≤ v (B r i j) := by
    have hh := edgeFar_integral_of_congr v (A (i,r) (j,r))
      (Matrix.blockDiagonal B (i,r) (j,r)) (hA _ _) (hDiff _ _)
    simpa only [Matrix.blockDiagonal_apply_eq] using hh
  apply edgeFarBlockUnits_of_det v B hB
  apply armHigherFoldMatrix_unit_of_congr v (Matrix.blockDiagonal B) A
  · intro a b
    rw [Matrix.blockDiagonal_apply]
    split_ifs
    · exact hB _ _ _
    · simp
  · exact hA
  · intro a b
    rw [v.map_sub_swap]
    exact hDiff a b
  · exact hUnit

#print axioms edgeFarBlockUnits_of_det
#print axioms edgeFarBlockUnits_of_congr
theorem armHigherTypeLabels_same_residue (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (R C : ArmHigherResidualType) (w t : ℕ)
    (hn : 0<n) (hp : 0<p)
    (hR : R.cell ∈ armHigherResidueCells D M u ((p:ℚ)/n))
    (hC : C.cell ∈ armHigherResidueCells D M u ((p:ℚ)/n))
    (hw : (w:ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p R)
    (ht : (t:ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p C)
    (hmod : w%p=t%p) : R.cell=C.cell ∧ R.parity=C.parity := by
  obtain ⟨ωa,ha0,hap,hal,hah,hpa,hea⟩ := (armHigher_type_labels_mem M n p R _).mp hw
  obtain ⟨ωb,hb0,hbp,hbl,hbh,hpb,heb⟩ := (armHigher_type_labels_mem M n p C _).mp ht
  have hωa : (w:ℤ)%(p:ℤ)=ωa := by
    have he : (w:ℤ)=ωa+(p:ℤ)*R.period := by omega
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt ha0 hap]
  have hωb : (t:ℤ)%(p:ℤ)=ωb := by
    have he : (t:ℤ)=ωb+(p:ℤ)*C.period := by omega
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hb0 hbp]
  have hmodZ : (w:ℤ)%(p:ℤ)=(t:ℤ)%(p:ℤ) := by exact_mod_cast hmod
  have hω : ωa=ωb := hωa.symm.trans (hmodZ.trans hωb)
  rw [← hω] at hbl hbh hpb
  have hpar : R.parity=C.parity := by
    have he : (if R.parity then (1:ℤ) else 0)=(if C.parity then (1:ℤ) else 0) :=
      hpa.symm.trans hpb
    cases hr : R.parity <;> cases hc : C.parity <;> simp_all
  have hnq : (0:ℚ)<n := by exact_mod_cast hn
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp) hnq
  have hs := armHigherFoldCuts_pairwise (armHigherResidueCuts D M ((p:ℚ)/n))
    [0,(p:ℚ)/n] (by simpa using hx)
  rw [armHigherResidueCells,if_neg (not_le.mpr hx)] at hR hC
  have hcell : R.cell=C.cell := pivotCount_cells_overlap hs hR hC ((ωa:ℚ)/n)
    ((le_div_iff₀ hnq).mpr (by simpa [mul_comm] using hal))
    ((div_lt_iff₀ hnq).mpr (by simpa [mul_comm] using hah))
    ((le_div_iff₀ hnq).mpr (by simpa [mul_comm] using hbl))
    ((div_lt_iff₀ hnq).mpr (by simpa [mul_comm] using hbh))
  exact ⟨hcell,hpar⟩

#print axioms armHigherTypeLabels_same_residue

private def edgeFarRowBlocks {K : Type*} [Field K] {ρ : Type*} {m n : ℕ}
    (C : ρ → Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n × ρ) K :=
  fun i a => C a.2 i a.1

private def edgeFarLoadBlocks {K : Type*} [Field K] {ρ : Type*} {n k : ℕ}
    (L : ρ → Matrix (Fin n) (Fin k) K) : Matrix (Fin n × ρ) (Fin k) K :=
  fun a j => L a.2 a.1 j

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_blockProjection_sum {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {m n k : ℕ}
    (C : ρ → Matrix (Fin m) (Fin n) K)
    (E : ρ → Matrix (Fin n) (Fin n) K)
    (L : ρ → Matrix (Fin n) (Fin k) K) :
    edgeFarRowBlocks C * Matrix.blockDiagonal E * edgeFarLoadBlocks L =
      ∑ r : ρ, C r * E r * L r := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [edgeFarRowBlocks,edgeFarLoadBlocks,Matrix.blockDiagonal_apply]
  simp
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply,Matrix.mul_apply]

private def edgeFarBlockSlice {K : Type*} [Field K] {ρ J : Type*} {n : ℕ}
    (B : Matrix (Fin n × ρ) J K) (w : ρ) : Matrix (Fin n) J K :=
  fun i j => B (i,w) j
set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_supportedRow_action {K : Type*} [Field K]
    {ρ J : Type*} [Fintype ρ] [DecidableEq ρ] {m n : ℕ}
    (w : ρ) (C : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n × ρ) J K) :
    edgeFarRowBlocks (fun r => if r=w then C else 0)*B =
      C*edgeFarBlockSlice B w := by
  ext i j
  simp only [edgeFarRowBlocks,edgeFarBlockSlice,Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  have hterm (r : ρ) : (if r=w then C else 0) i x*B (x,r) j =
      if r=w then C i x*B (x,w) j else 0 := by
    by_cases hr : r=w
    · subst r
      simp
    · simp [hr]
  simp_rw [hterm]
  simp

#print axioms edgeFar_blockProjection_sum
#print axioms edgeFar_supportedRow_action
private theorem edgeFar_mul_rowBlocks {K : Type*} [Field K] {ρ : Type*} {m n k : ℕ}
    (C : Matrix (Fin m) (Fin n) K) (A : ρ → Matrix (Fin n) (Fin k) K) :
    C*edgeFarRowBlocks A = edgeFarRowBlocks (fun r => C*A r) := by
  ext i j
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_supportedRow_blocks {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {m n : ℕ}
    (w : ρ) (C : Matrix (Fin m) (Fin n) K)
    (E : ρ → Matrix (Fin n) (Fin n) K) :
    edgeFarRowBlocks (fun r => if r=w then C else 0)*Matrix.blockDiagonal E =
      edgeFarRowBlocks (fun r => if r=w then C*E w else 0) := by
  ext i ⟨j,r⟩
  rw [edgeFar_mul_blockDiagonal]
  by_cases hr : r=w
  · subst r
    simp [edgeFarRowBlocks,Matrix.mul_apply]
  · simp [edgeFarRowBlocks,Matrix.mul_apply,hr]

private theorem edgeFar_supportedProjection {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {m n k : ℕ}
    (w : ρ) (C : Matrix (Fin m) (Fin n) K)
    (E : ρ → Matrix (Fin n) (Fin n) K)
    (L : ρ → Matrix (Fin n) (Fin k) K) :
    edgeFarRowBlocks (fun r => if r=w then C else 0)*
      Matrix.blockDiagonal E*edgeFarLoadBlocks L = C*E w*L w := by
  rw [edgeFar_supportedRow_blocks,edgeFar_supportedRow_action]
  rfl

private def edgeFarFirstBlocks {K : Type*} [Field K]
    {ρ : Type*} [DecidableEq ρ] {n : ℕ}
    (B : ρ → Matrix (Fin n) (Fin n) K)
    (L R : ρ → Matrix (Fin n) (Fin 2) K) (c : ρ → ρ → K)
    (J : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n × ρ) (Fin n × ρ) K :=
  fun a b => (if a.2=b.2 then B a.2 else c a.2 b.2 • (L a.2*J*(R b.2).transpose)) a.1 b.1

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarFirstBlocks_row {K : Type*} [Field K]
    {ρ : Type*} [DecidableEq ρ] {n : ℕ}
    (B : ρ → Matrix (Fin n) (Fin n) K)
    (L R : ρ → Matrix (Fin n) (Fin 2) K) (c : ρ → ρ → K)
    (J : Matrix (Fin 2) (Fin 2) K) (w : ρ) :
    edgeFarBlockSlice (edgeFarFirstBlocks B L R c J) w =
      edgeFarRowBlocks (fun r => if r=w then B w else c w r • (L w*J*(R r).transpose)) := by
  ext i ⟨j,r⟩
  by_cases hr : r=w
  · subst r
    rfl
  · simp [edgeFarBlockSlice,edgeFarFirstBlocks,edgeFarRowBlocks,hr,Ne.symm hr]

private theorem edgeFar_supportedFirstProjection {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (w : ρ) (C : Matrix (Fin 1) (Fin n) K)
    (E B : ρ → Matrix (Fin n) (Fin n) K)
    (L R : ρ → Matrix (Fin n) (Fin 2) K) (c : ρ → ρ → K)
    (J : Matrix (Fin 2) (Fin 2) K) :
    edgeFarRowBlocks (fun r => if r=w then C else 0)*Matrix.blockDiagonal E*
      edgeFarFirstBlocks B L R c J*Matrix.blockDiagonal E*edgeFarLoadBlocks L =
      ∑ r : ρ, (C*E w*(if r=w then B w else c w r • (L w*J*(R r).transpose)))*E r*L r := by
  rw [edgeFar_supportedRow_blocks,edgeFar_supportedRow_action,
    edgeFarFirstBlocks_row,edgeFar_mul_rowBlocks,edgeFar_blockProjection_sum]

#print axioms edgeFar_supportedRow_blocks
#print axioms edgeFar_supportedProjection
#print axioms edgeFarFirstBlocks_row
#print axioms edgeFar_supportedFirstProjection
private theorem edgeFar_crossCorrection_sum {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (w : ρ) (g : Matrix (Fin 1) (Fin 2) K)
    (C C₁ : Matrix (Fin 1) (Fin n) K)
    (E B : ρ → Matrix (Fin n) (Fin n) K)
    (L R : ρ → Matrix (Fin n) (Fin 2) K) (c : ρ → ρ → K)
    (J : Matrix (Fin 2) (Fin 2) K) :
    (∑ r : ρ, ((if r=w then C₁ else c w r • (g*J*(R r).transpose)) -
      C*E w*(if r=w then B w else c w r • (L w*J*(R r).transpose)))*E r*L r) =
    (C₁-C*E w*B w)*E w*L w +
      ∑ r : ρ, if r=w then 0 else
        c w r • ((g-C*E w*L w)*J*((R r).transpose*E r*L r)) := by
  have hterm (r : ρ) :
      ((if r=w then C₁ else c w r • (g*J*(R r).transpose)) -
        C*E w*(if r=w then B w else c w r • (L w*J*(R r).transpose)))*E r*L r =
      (if r=w then (C₁-C*E w*B w)*E w*L w else 0) +
      (if r=w then 0 else c w r • ((g-C*E w*L w)*J*((R r).transpose*E r*L r))) := by
    by_cases hr : r=w
    · subst r
      simp
    · simp only [hr,ite_false,zero_add]
      exact edgeFar_crossCorrection_factor (c w r) g C (E w) (E r) (L w) (R r) (L r) J
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

/-- The first coefficient of the global block projection is the local
coefficient plus the explicitly computed complete-residue cross correction. -/
private theorem edgeFar_globalFirst_projection {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (w : ρ) (g g₁ : Matrix (Fin 1) (Fin 2) K)
    (C C₁ : Matrix (Fin 1) (Fin n) K)
    (E B : ρ → Matrix (Fin n) (Fin n) K)
    (L R L₁ : ρ → Matrix (Fin n) (Fin 2) K) (c : ρ → ρ → K)
    (J : Matrix (Fin 2) (Fin 2) K) :
    g₁-edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))*
        Matrix.blockDiagonal E*edgeFarLoadBlocks L -
      edgeFarRowBlocks (fun r => if r=w then C else 0)*
        (Matrix.blockDiagonal E*edgeFarLoadBlocks L₁ -
          Matrix.blockDiagonal E*edgeFarFirstBlocks B L R c J*
            Matrix.blockDiagonal E*edgeFarLoadBlocks L) =
    (g₁-C₁*E w*L w-C*(E w*L₁ w-E w*B w*E w*L w)) -
      ∑ r : ρ, if r=w then 0 else
        c w r • ((g-C*E w*L w)*J*((R r).transpose*E r*L r)) := by
  let F := fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose)
  let A := fun r => C*E w*(if r=w then B w else c w r • (L w*J*(R r).transpose))
  have hs : (∑ r : ρ, F r*E r*L r)-(∑ r : ρ, A r*E r*L r) =
      (C₁-C*E w*B w)*E w*L w +
        ∑ r : ρ, if r=w then 0 else
          c w r • ((g-C*E w*L w)*J*((R r).transpose*E r*L r)) := by
    rw [← Finset.sum_sub_distrib]
    simp only [← Matrix.sub_mul]
    exact edgeFar_crossCorrection_sum w g C C₁ E B L R c J
  rw [Matrix.mul_sub]
  simp only [← Matrix.mul_assoc]
  rw [edgeFar_blockProjection_sum,edgeFar_supportedProjection,edgeFar_supportedFirstProjection]
  change g₁-(∑ r : ρ, F r*E r*L r) -
      (C*E w*L₁ w-(∑ r : ρ, A r*E r*L r)) = _
  have he : g₁-(∑ r : ρ, F r*E r*L r) -
      (C*E w*L₁ w-(∑ r : ρ, A r*E r*L r)) =
      g₁-((∑ r : ρ, F r*E r*L r)-(∑ r : ρ, A r*E r*L r))-C*E w*L₁ w := by abel
  rw [he,hs]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

#print axioms edgeFar_crossCorrection_sum
#print axioms edgeFar_globalFirst_projection
private theorem edgeFar_inverse_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (a b : K)
    (ha : v a=0) (hb : v b=0) (hab : (1 : WithTop ℤ) ≤ v (a-b)) :
    (1 : WithTop ℤ) ≤ v (a⁻¹-b⁻¹) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have he : a⁻¹-b⁻¹ = -(a-b)/(a*b) := by field_simp [ha0,hb0] <;> ring
  rw [he,div_eq_mul_inv,AddValuation.map_mul,AddValuation.map_neg,
    AddValuation.map_inv,AddValuation.map_mul,ha,hb,add_zero,neg_zero,add_zero]
  exact hab

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarResidue_inverse_natDiff {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (r w : ℕ)
    (hInv : 0 ≤ v (((r : K)-(w : K))⁻¹)) :
    ∃ a : edgeFarIntegerRing v,
      (a : K) = ((r : K)-(w : K))⁻¹ ∧
      IsLocalRing.residue (edgeFarIntegerRing v) a =
        ((r : IsLocalRing.ResidueField (edgeFarIntegerRing v))-
          (w : IsLocalRing.ResidueField (edgeFarIntegerRing v)))⁻¹ := by
  let q := IsLocalRing.residue (edgeFarIntegerRing v)
  let d : edgeFarIntegerRing v := (r : edgeFarIntegerRing v)-(w : edgeFarIntegerRing v)
  let a : edgeFarIntegerRing v := ⟨((r : K)-(w : K))⁻¹,hInv⟩
  have hred : q d = (r : IsLocalRing.ResidueField (edgeFarIntegerRing v))-
      (w : IsLocalRing.ResidueField (edgeFarIntegerRing v)) := by simp [d]
  refine ⟨a,rfl,?_⟩
  rw [← hred]
  by_cases hd : (r : K)-(w : K)=0
  · have hdR : d=0 := Subtype.ext hd
    have haR : a=0 := Subtype.ext (by change ((r : K)-(w : K))⁻¹=0; rw [hd,inv_zero])
    rw [hdR,haR,map_zero,inv_zero]
  · have hmul : a*d=1 := Subtype.ext (inv_mul_cancel₀ hd)
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,hmul,map_one]

#print axioms edgeFar_inverse_congr
#print axioms edgeFarResidue_inverse_natDiff
private theorem edgeFarProjection_reindex {K : Type*} [Field K]
    {P T I R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
    (A : Matrix P P K) (C : Matrix I P K) (L : Matrix P T K) (G : Matrix I T K)
    (eR eC : R ≃ P) :
    G-C*A⁻¹*L = G-C.submatrix id eC*(A.submatrix eR eC)⁻¹*L.submatrix eR id := by
  rw [Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

#print axioms edgeFarProjection_reindex
private theorem edgeFar_wedge_scalarCorrection {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P : K) (u w u₀ u₁ w₀ w₁ : K × K) (a b : K)
    (hP : v P=1)
    (hu₀ : 0≤v u₀.1 ∧ 0≤v u₀.2) (hu₁ : 0≤v u₁.1 ∧ 0≤v u₁.2)
    (hw₀ : 0≤v w₀.1 ∧ 0≤v w₀.2) (hw₁ : 0≤v w₁.1 ∧ 0≤v w₁.2)
    (ha : 0≤v a) (hb : 0≤v b)
    (hU : (2 : WithTop ℤ)≤v (u.1-u₀.1-P*(u₁.1+a*u₀.1)) ∧
      (2 : WithTop ℤ)≤v (u.2-u₀.2-P*(u₁.2+a*u₀.2)))
    (hW : (2 : WithTop ℤ)≤v (w.1-w₀.1-P*(w₁.1+b*w₀.1)) ∧
      (2 : WithTop ℤ)≤v (w.2-w₀.2-P*(w₁.2+b*w₀.2))) :
    (2 : WithTop ℤ)≤v ((u.1*w.2-u.2*w.1)-(u₀.1*w₀.2-u₀.2*w₀.1)-
      P*((u₀.1*w₁.2-u₀.2*w₁.1)+(u₁.1*w₀.2-u₁.2*w₀.1)+
        (a+b)*(u₀.1*w₀.2-u₀.2*w₀.1))) := by
  have hmul (s t : K) (hs : 0≤v s) (ht : 0≤v t) : 0≤v (s*t) := by
    rw [AddValuation.map_mul]
    exact add_nonneg hs ht
  have hU₁ : 0≤v (u₁.1+a*u₀.1) ∧ 0≤v (u₁.2+a*u₀.2) :=
    ⟨(le_min hu₁.1 (hmul a u₀.1 ha hu₀.1)).trans (v.map_add _ _),
      (le_min hu₁.2 (hmul a u₀.2 ha hu₀.2)).trans (v.map_add _ _)⟩
  have hW₁ : 0≤v (w₁.1+b*w₀.1) ∧ 0≤v (w₁.2+b*w₀.2) :=
    ⟨(le_min hw₁.1 (hmul b w₀.1 hb hw₀.1)).trans (v.map_add _ _),
      (le_min hw₁.2 (hmul b w₀.2 hb hw₀.2)).trans (v.map_add _ _)⟩
  have hh := edgeFar_wedge_expansion v P u w u₀ (u₁.1+a*u₀.1,u₁.2+a*u₀.2)
    w₀ (w₁.1+b*w₀.1,w₁.2+b*w₀.2) hP hu₀ hU₁ hw₀ hW₁ hU hW
  convert hh using 1 <;> congr 1 <;> ring

/-- An error in the first coefficient of valuation one contributes only
valuation two after multiplication by P. -/
private theorem edgeFar_correctFirst {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P x a b c : K) (hP : v P=1)
    (hx : (2 : WithTop ℤ)≤v (x-a-P*b))
    (hbc : (1 : WithTop ℤ)≤v (b-c)) :
    (2 : WithTop ℤ)≤v (x-a-P*c) := by
  have he : x-a-P*c=(x-a-P*b)+P*(b-c) := by ring
  rw [he]
  have hmul : (2 : WithTop ℤ)≤v (P*(b-c)) := by
    rw [AddValuation.map_mul,hP]
    simpa only [show (1 : WithTop ℤ)+1=2 by norm_num] using
      add_le_add (le_refl (1 : WithTop ℤ)) hbc
  exact (le_min hx hmul).trans (v.map_add _ _)

#print axioms edgeFar_wedge_scalarCorrection
#print axioms edgeFar_correctFirst

private theorem edgeFarNative_square (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) :
    (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length := by
  have hh := Fintype.card_congr
    ((edgeFarNativeIndex M n p Q m hEven false hp hpodd).symm.trans
      (edgeFarNativeIndex M n p Q m hEven true hp hpodd))
  simpa using hh

private noncomputable def edgeFarNativeRowIndex (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) :
    (Fin (Q.principalPeriods+m) × Fin p) ≃
      Fin (armHigherBorderedPivotLabels M n p Q true).length :=
  (Equiv.prodComm _ _).trans (edgeFarNativeIndex M n p Q m hEven true hp hpodd)

private noncomputable def edgeFarNativeColIndex (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) :
    (Fin (Q.principalPeriods+m) × Fin p) ≃
      Fin (armHigherBorderedPivotLabels M n p Q true).length :=
  ((Equiv.prodComm _ _).trans (edgeFarNativeIndex M n p Q m hEven false hp hpodd)).trans
    (finCongr (edgeFarNative_square M n p Q m hEven hp hpodd))

private theorem edgeFarNativeRowIndex_getD (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) (a : Fin (Q.principalPeriods+m) × Fin p) :
    (armHigherBorderedPivotLabels M n p Q true).getD
      (edgeFarNativeRowIndex M n p Q m hEven hp hpodd a).val 0 =
      armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a :=
  edgeFarNativeIndex_getD M n p Q m hEven true hp hpodd (a.2,a.1)

private theorem edgeFarNativeColIndex_getD (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) (a : Fin (Q.principalPeriods+m) × Fin p) :
    (armHigherBorderedPivotLabels M n p Q false).getD
      (edgeFarNativeColIndex M n p Q m hEven hp hpodd a).val 0 =
      armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false a :=
  edgeFarNativeIndex_getD M n p Q m hEven false hp hpodd (a.2,a.1)

private theorem edgeFarNativePivot_entry {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) (a b : Fin (Q.principalPeriods+m) × Fin p) :
    ((armHigherBorderedPivotMatrix D M n p Q z).submatrix
      (edgeFarNativeRowIndex M n p Q m hEven hp hpodd)
      (edgeFarNativeColIndex M n p Q m hEven hp hpodd)) a b =
      armHigherBorderedAmbient D M n p Q z
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a)
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false b) := by
  change armHigherBorderedAmbient D M n p Q z
    ((armHigherBorderedPivotLabels M n p Q true).getD
      (edgeFarNativeRowIndex M n p Q m hEven hp hpodd a).val 0)
    ((armHigherBorderedPivotLabels M n p Q false).getD
      (edgeFarNativeColIndex M n p Q m hEven hp hpodd b).val 0) = _
  rw [edgeFarNativeRowIndex_getD,edgeFarNativeColIndex_getD]

#print axioms edgeFarNative_square
#print axioms edgeFarNativePivot_entry
set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeProjectedRow_reindex {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) :
    let A := armHigherBorderedAmbient D M n p Q z
    let F := fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)
    let row := fun i : Fin (armHigherBorderedLabels D M n deleted p Q true).length =>
      (armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)
    let nodeR := armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) true
    let nodeC := armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) false
    let C : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length)
        (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun i a => edgeFarAugment A (row i) (nodeC a,false)
    let U0 : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad F (nodeR a,false) k
    let U1 : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length) (Fin 2) K :=
      fun i k => edgeFarLoad F (row i) k
    armHigherBorderedProjectedRow D M n deleted p Q z =
      U1-C*((armHigherBorderedPivotMatrix D M n p Q z).submatrix
        (edgeFarNativeRowIndex M n p Q m hEven hp hpodd)
        (edgeFarNativeColIndex M n p Q m hEven hp hpodd))⁻¹*U0 := by
  let A := armHigherBorderedAmbient D M n p Q z
  let F := fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)
  let row := fun i : Fin (armHigherBorderedLabels D M n deleted p Q true).length =>
    (armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)
  let N := armHigherBorderedPivotMatrix D M n p Q z
  let C0 : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length)
      (Fin (armHigherBorderedPivotLabels M n p Q true).length) K :=
    fun i a => edgeFarAugment A (row i) ((armHigherBorderedPivotLabels M n p Q false).getD a.val 0,false)
  let L0 : Matrix (Fin (armHigherBorderedPivotLabels M n p Q true).length) (Fin 2) K :=
    fun a k => edgeFarLoad F ((armHigherBorderedPivotLabels M n p Q true).getD a.val 0,false) k
  let G : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length) (Fin 2) K :=
    fun i k => edgeFarLoad F (row i) k
  let eR := edgeFarNativeRowIndex M n p Q m hEven hp hpodd
  let eC := edgeFarNativeColIndex M n p Q m hEven hp hpodd
  let CP : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length)
      (Fin (Q.principalPeriods+m) × Fin p) K := fun i a => edgeFarAugment A (row i)
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false a,false)
  let LP : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K := fun a k => edgeFarLoad F
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a,false) k
  change G-C0*N⁻¹*L0=G-CP*(N.submatrix eR eC)⁻¹*LP
  rw [edgeFarProjection_reindex N C0 L0 G eR eC]
  have hC : C0.submatrix id eC=CP := by
    ext i a
    change edgeFarAugment A (row i) ((armHigherBorderedPivotLabels M n p Q false).getD (eC a).val 0,false)=_
    rw [edgeFarNativeColIndex_getD]
  have hL : L0.submatrix eR id=LP := by
    ext a k
    change edgeFarLoad F ((armHigherBorderedPivotLabels M n p Q true).getD (eR a).val 0,false) k=_
    rw [edgeFarNativeRowIndex_getD]
  rw [hC,hL]
set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeProjectedCol_reindex {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) :
    let A := armHigherBorderedAmbient D M n p Q z
    let F := fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)
    let col := fun j : Fin (armHigherBorderedLabels D M n deleted p Q true).length =>
      (armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)
    let nodeR := armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) true
    let nodeC := armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) false
    let B : Matrix (Fin (Q.principalPeriods+m) × Fin p)
        (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
      fun a j => edgeFarAugment A (nodeR a,false) (col j)
    let V0 : Matrix (Fin 2) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun k a => edgeFarLoad F (nodeC a,false) k
    let V1 : Matrix (Fin 2) (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
      fun k j => edgeFarLoad F (col j) k
    armHigherBorderedProjectedCol D M n deleted p Q z =
      V1-V0*((armHigherBorderedPivotMatrix D M n p Q z).submatrix
        (edgeFarNativeRowIndex M n p Q m hEven hp hpodd)
        (edgeFarNativeColIndex M n p Q m hEven hp hpodd))⁻¹*B := by
  let A := armHigherBorderedAmbient D M n p Q z
  let F := fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)
  let col := fun j : Fin (armHigherBorderedLabels D M n deleted p Q true).length =>
    (armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)
  let N := armHigherBorderedPivotMatrix D M n p Q z
  let C0 : Matrix (Fin 2) (Fin (armHigherBorderedPivotLabels M n p Q true).length) K :=
    fun k a => edgeFarLoad F ((armHigherBorderedPivotLabels M n p Q false).getD a.val 0,false) k
  let L0 : Matrix (Fin (armHigherBorderedPivotLabels M n p Q true).length)
      (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
    fun a j => edgeFarAugment A ((armHigherBorderedPivotLabels M n p Q true).getD a.val 0,false) (col j)
  let G : Matrix (Fin 2) (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
    fun k j => edgeFarLoad F (col j) k
  let eR := edgeFarNativeRowIndex M n p Q m hEven hp hpodd
  let eC := edgeFarNativeColIndex M n p Q m hEven hp hpodd
  let CP : Matrix (Fin 2) (Fin (Q.principalPeriods+m) × Fin p) K := fun k a => edgeFarLoad F
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false a,false) k
  let LP : Matrix (Fin (Q.principalPeriods+m) × Fin p)
      (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K := fun a j => edgeFarAugment A
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a,false) (col j)
  change G-C0*N⁻¹*L0=G-CP*(N.submatrix eR eC)⁻¹*LP
  rw [edgeFarProjection_reindex N C0 L0 G eR eC]
  have hC : C0.submatrix id eC=CP := by
    ext k a
    change edgeFarLoad F ((armHigherBorderedPivotLabels M n p Q false).getD (eC a).val 0,false) k=_
    rw [edgeFarNativeColIndex_getD]
  have hL : L0.submatrix eR id=LP := by
    ext a j
    change edgeFarAugment A ((armHigherBorderedPivotLabels M n p Q true).getD (eR a).val 0,false) (col j)=_
    rw [edgeFarNativeRowIndex_getD]
  rw [hC,hL]
#print axioms edgeFarNativeProjectedRow_reindex
#print axioms edgeFarNativeProjectedCol_reindex
/-- The ideal leading load is valid on every residue, including strip residues. -/
noncomputable def armHigherNativeLeadingLoad (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p w : ℕ) : ℚ :=
  armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (((w%p:ℕ):ℚ)/n) (w/p) false false

/-- The first load uses the actual rounded native prefix at every residue. -/
noncomputable def armHigherNativeFirstLoad {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p w : ℕ) : K :=
  ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)-
    (armHigherNativeLeadingLoad D M n p w : K))/(p:K)

/-- Native leading ambient model grouped by the exact residue coordinate. -/
noncomputable def armHigherNativeLeadingEntry {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) (w t : ℕ) : K :=
  if w%p=t%p then
    (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q
      (armHigherAmbientPointCell n (w%p)) false (w/p) (t/p)).eval₂ (algebraMap ℚ K) z
  else 0

/-- Native first ambient model: exact same-residue quotient and the
residue-only inverse difference on off-residue pairs. -/
noncomputable def armHigherNativeFirstEntry {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) (w t : ℕ) : K :=
  if w%p=t%p then
    (armHigherBorderedAmbient D M n p Q z w t-armHigherNativeLeadingEntry D M n p Q z w t)/(p:K)
  else
    ((armHigherNativeLeadingLoad D M n p t : K)-(armHigherNativeLeadingLoad D M n p w : K))/
      (((t%p:ℕ):K)-((w%p:ℕ):K))

private theorem edgeFar_nodeDifference_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p w t : ℕ) (hP : v (p:K)=1) :
    (1 : WithTop ℤ) ≤ v (((t:K)-(w:K))-(((t%p:ℕ):K)-((w%p:ℕ):K))) := by
  have ht : ((t%p:ℕ):K)+(p:K)*((t/p:ℕ):K)=(t:K) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun a : ℕ => (a:K)) (Nat.mod_add_div t p)
  have hw : ((w%p:ℕ):K)+(p:K)*((w/p:ℕ):K)=(w:K) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun a : ℕ => (a:K)) (Nat.mod_add_div w p)
  have he : ((t:K)-(w:K))-(((t%p:ℕ):K)-((w%p:ℕ):K)) =
      (p:K)*(((t/p:ℕ):K)-((w/p:ℕ):K)) := by linear_combination -ht+hw
  have hq : 0≤v (((t/p:ℕ):K)-((w/p:ℕ):K)) :=
    ((t/p : edgeFarIntegerRing v)-(w/p : edgeFarIntegerRing v)).property
  rw [he,AddValuation.map_mul,hP]
  simpa only [add_zero] using add_le_add (le_refl (1 : WithTop ℤ)) hq

private theorem edgeFar_offDenominator_replace {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P A N a b : K)
    (hP : v P=1) (hN : 0≤v N) (ha : v a=0) (hb : v b=0)
    (hab : (1 : WithTop ℤ)≤v (a-b))
    (hRaw : (2 : WithTop ℤ)≤v (A-P*N/a)) :
    (2 : WithTop ℤ)≤v (A-P*N/b) := by
  have hInv := edgeFar_inverse_congr v a b ha hb hab
  have hPN : (1 : WithTop ℤ)≤v (P*N) := by
    rw [AddValuation.map_mul,hP]
    simpa only [add_zero] using add_le_add (le_refl (1 : WithTop ℤ)) hN
  have hError : (2 : WithTop ℤ)≤v (P*N*(a⁻¹-b⁻¹)) := by
    rw [AddValuation.map_mul]
    simpa only [show (1 : WithTop ℤ)+1=2 by norm_num] using add_le_add hPN hInv
  have he : A-P*N/b=(A-P*N/a)+P*N*(a⁻¹-b⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  exact (le_min hRaw hError).trans (v.map_add _ _)
theorem armHigherNativeEntry_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (w t : ℕ)
    (hpv : PAdicVal v p) (hP : v (p:K)=1)
    (hw : 0≤v (armHigherNativeLeadingLoad D M n p w : K))
    (ht : 0≤v (armHigherNativeLeadingLoad D M n p t : K))
    (hRaw : w%p≠t%p → (2 : WithTop ℤ)≤v
      (armHigherBorderedAmbient D M n p Q z w t-
        (p:K)*((armHigherNativeLeadingLoad D M n p t : K)-
          (armHigherNativeLeadingLoad D M n p w : K))/((t:K)-(w:K)))) :
    (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
      armHigherNativeLeadingEntry D M n p Q z w t-
      (p:K)*armHigherNativeFirstEntry D M n p Q z w t) := by
  have hp0 : (p:K)≠0 := by intro h; simp [h] at hP
  by_cases hres : w%p=t%p
  · simp only [armHigherNativeFirstEntry,hres,ite_true]
    have he : armHigherBorderedAmbient D M n p Q z w t-
        armHigherNativeLeadingEntry D M n p Q z w t-
        (p:K)*((armHigherBorderedAmbient D M n p Q z w t-
          armHigherNativeLeadingEntry D M n p Q z w t)/(p:K))=0 := by
      field_simp [hp0]
      <;> ring
    rw [he,AddValuation.map_zero]
    exact le_top
  · simp only [armHigherNativeLeadingEntry,armHigherNativeFirstEntry,hres,ite_false,sub_zero,
      mul_div_assoc]
    simpa only [mul_div_assoc] using edgeFar_offDenominator_replace v (p:K)
      (armHigherBorderedAmbient D M n p Q z w t)
      ((armHigherNativeLeadingLoad D M n p t : K)-(armHigherNativeLeadingLoad D M n p w : K))
      ((t:K)-(w:K)) (((t%p:ℕ):K)-((w%p:ℕ):K)) hP (v.map_le_sub ht hw)
      (ambient_node_unit v hpv w t hres)
      (ambient_node_unit v hpv (w%p) (t%p) (by simpa only [Nat.mod_mod] using hres))
      (edgeFar_nodeDifference_congr v p w t hP) (hRaw hres)

theorem armHigherNativeFirstEntry_integral {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (w t : ℕ)
    (hpv : PAdicVal v p) (hP : v (p:K)=1)
    (hw : 0≤v (armHigherNativeLeadingLoad D M n p w : K))
    (ht : 0≤v (armHigherNativeLeadingLoad D M n p t : K))
    (hLeading : w%p=t%p → (1 : WithTop ℤ)≤v
      (armHigherBorderedAmbient D M n p Q z w t-armHigherNativeLeadingEntry D M n p Q z w t)) :
    0≤v (armHigherNativeFirstEntry D M n p Q z w t) := by
  by_cases hres : w%p=t%p
  · simp only [armHigherNativeFirstEntry,hres,ite_true]
    exact edgeFar_firstCoefficient_integral v (p:K)
      (armHigherBorderedAmbient D M n p Q z w t)
      (armHigherNativeLeadingEntry D M n p Q z w t) hP (hLeading hres)
  · simp only [armHigherNativeFirstEntry,hres,ite_false]
    rw [div_eq_mul_inv,AddValuation.map_mul,AddValuation.map_inv,
      ambient_node_unit v hpv (w%p) (t%p) (by simpa only [Nat.mod_mod] using hres),neg_zero,add_zero]
    exact v.map_le_sub ht hw

theorem armHigherNativeFirstLoad_integral {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p w : ℕ) (hP : v (p:K)=1)
    (hLeading : (1 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*
      (armHigherNativePrefix D M n false w : K)-(armHigherNativeLeadingLoad D M n p w : K))) :
    0≤v (armHigherNativeFirstLoad (K := K) D M n p w) := by
  exact edgeFar_firstCoefficient_integral v (p:K)
    ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K))
    (armHigherNativeLeadingLoad D M n p w : K) hP hLeading

theorem armHigherNativeLoad_digits {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p w : ℕ) (hp : (p:K)≠0) :
    (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K) =
      (armHigherNativeLeadingLoad D M n p w : K)+(p:K)*armHigherNativeFirstLoad D M n p w := by
  unfold armHigherNativeFirstLoad
  field_simp [hp]
  <;> ring

#print axioms armHigherNativeEntry_digits
#print axioms armHigherNativeFirstEntry_integral
#print axioms armHigherNativeFirstLoad_integral
#print axioms armHigherNativeLoad_digits
private theorem edgeFar_map_projection_numerators {R K : Type*} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (B B₁ : Matrix (Fin n) (Fin n) R)
    (c₀ c₁ l₀ l₁ : Fin n → R) (g₀ g₁ : R)
    (hd : (f.mapMatrix B).det≠0) :
    let d := B.det
    let U₀ := B.adjugate *ᵥ l₀
    let U₁ := B.adjugate *ᵥ (fun i => d*l₁ i-(B₁ *ᵥ U₀) i)
    let A := f.mapMatrix B
    let A₁ := f.mapMatrix B₁
    (f (g₀*d^2-(c₀ ⬝ᵥ U₀)*d) =
      A.det^2*(f g₀-(f ∘ c₀) ⬝ᵥ (A⁻¹ *ᵥ (f ∘ l₀)))) ∧
    (f (g₁*d^2-(c₀ ⬝ᵥ U₁)-(c₁ ⬝ᵥ U₀)*d) =
      A.det^2*(f g₁-(f ∘ c₁) ⬝ᵥ (A⁻¹ *ᵥ (f ∘ l₀))-
        (f ∘ c₀) ⬝ᵥ (A⁻¹ *ᵥ (f ∘ l₁)-
          A⁻¹ *ᵥ (A₁ *ᵥ (A⁻¹ *ᵥ (f ∘ l₀)))))) := by
  let A := f.mapMatrix B
  let A₁ := f.mapMatrix B₁
  let U₀ := B.adjugate *ᵥ l₀
  have hU₀ : f ∘ U₀=A.adjugate *ᵥ (f ∘ l₀) := by
    funext i
    change f ((B.adjugate *ᵥ l₀) i)=(A.adjugate *ᵥ (f ∘ l₀)) i
    rw [RingHom.map_mulVec]
    change ((f.mapMatrix B.adjugate) *ᵥ (f ∘ l₀)) i=_
    rw [RingHom.map_adjugate]
  have hU₁ : f ∘ (B.adjugate *ᵥ (fun i => B.det*l₁ i-(B₁ *ᵥ U₀) i)) =
      A.adjugate *ᵥ (fun i => A.det*f (l₁ i)-(A₁ *ᵥ (A.adjugate *ᵥ (f ∘ l₀))) i) := by
    funext i
    rw [Function.comp_apply,RingHom.map_mulVec]
    change ((f.mapMatrix B.adjugate) *ᵥ
      (f ∘ (fun i => B.det*l₁ i-(B₁ *ᵥ U₀) i))) i=_
    rw [RingHom.map_adjugate]
    congr 1
    funext j
    simp only [Function.comp_apply,map_sub,map_mul,RingHom.map_det,RingHom.map_mulVec]
    change A.det*f (l₁ j)-(A₁ *ᵥ (f ∘ U₀)) j=_
    rw [hU₀]
  have hU₀' : f ∘ (B.adjugate *ᵥ l₀)=A.adjugate *ᵥ (f ∘ l₀) := hU₀
  have hU₁' : f ∘ (B.adjugate *ᵥ (fun i => B.det*l₁ i-(B₁ *ᵥ (B.adjugate *ᵥ l₀)) i)) =
      A.adjugate *ᵥ (fun i => A.det*f (l₁ i)-(A₁ *ᵥ (A.adjugate *ᵥ (f ∘ l₀))) i) := hU₁
  have hh := edgeFar_adjugate_projection A A₁ (f ∘ c₀) (f ∘ c₁)
    (f ∘ l₀) (f ∘ l₁) (f g₀) (f g₁) hd
  dsimp only
  simp only [map_sub,map_mul,map_pow,RingHom.map_det,RingHom.map_dotProduct,hU₀',hU₁']
  exact hh

#print axioms edgeFar_map_projection_numerators
private theorem edgeFar_ProjectDigits_eval {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (f : Polynomial ℚ →+* K)
    (hd : f ((if side then (armHigherLocalPivot D M u x Q T.cell T.parity).leading else
      (armHigherLocalPivot D M u x Q T.cell T.parity).leading.transpose).det)≠0) :
    let B := armHigherLocalPivot D M u x Q T.cell T.parity
    let rows := if side then B.rows else B.cols
    let cols := if side then B.cols else B.rows
    let B₀ := if side then B.leading else B.leading.transpose
    let B₁ := if side then B.first else B.first.transpose
    let A := f.mapMatrix B₀
    let A₁ := f.mapMatrix B₁
    let border := fun first (i : Fin B.rows.length) =>
      armHigherBorderDigit D M u x Q T (cols.getD i.val 0) first
    ∀ second : Bool,
      let γ₀ := fun j => if second then
        Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid T.cell) j false false) else 1
      let γ₁ := fun j => if second then
        Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid T.cell) j true false) else 0
      let l₀ := fun i : Fin B.rows.length => γ₀ (rows.getD i.val 0)
      let l₁ := fun i : Fin B.rows.length => γ₁ (rows.getD i.val 0)
      let g₀ := if T.border then 0 else γ₀ T.period
      let g₁ := if T.border then 0 else γ₁ T.period
      let digits := armHigherProjectDigits D M u x Q side T
      (f (if second then digits.leading.2 else digits.leading.1) =
        A.det^2*(f g₀-(f ∘ border false) ⬝ᵥ (A⁻¹ *ᵥ (f ∘ l₀)))) ∧
      (f (if second then digits.first.2 else digits.first.1) =
        A.det^2*(f g₁-(f ∘ border true) ⬝ᵥ (A⁻¹ *ᵥ (f ∘ l₀))-
          (f ∘ border false) ⬝ᵥ (A⁻¹ *ᵥ (f ∘ l₁)-
            A⁻¹ *ᵥ (A₁ *ᵥ (A⁻¹ *ᵥ (f ∘ l₀)))))) := by
  let B := armHigherLocalPivot D M u x Q T.cell T.parity
  let rows := if side then B.rows else B.cols
  let cols := if side then B.cols else B.rows
  let B₀ := if side then B.leading else B.leading.transpose
  let B₁ := if side then B.first else B.first.transpose
  let border := fun first (i : Fin B.rows.length) =>
    armHigherBorderDigit D M u x Q T (cols.getD i.val 0) first
  dsimp only
  intro second
  let γ₀ := fun j => if second then
    Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid T.cell) j false false) else 1
  let γ₁ := fun j => if second then
    Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid T.cell) j true false) else 0
  have hdet : (f.mapMatrix B₀).det≠0 := by
    rw [← RingHom.map_det]
    exact hd
  have hh := edgeFar_map_projection_numerators f B₀ B₁ (border false) (border true)
    (fun i => γ₀ (rows.getD i.val 0)) (fun i => γ₁ (rows.getD i.val 0))
    (if T.border then 0 else γ₀ T.period) (if T.border then 0 else γ₁ T.period) hdet
  cases second <;>
    simpa only [armHigherProjectDigits,B,rows,cols,B₀,B₁,border,γ₀,γ₁,
      Bool.false_eq_true,ite_false,ite_true] using hh

#print axioms edgeFar_ProjectDigits_eval
private theorem edgeFar_localFirst_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {n : ℕ}
    (G G' : Matrix (Fin 1) (Fin 2) K)
    (C C₁ C₁' : Matrix (Fin 1) (Fin n) K)
    (E B B' : Matrix (Fin n) (Fin n) K)
    (L L₁ L₁' : Matrix (Fin n) (Fin 2) K)
    (hC : ∀ i j, 0≤v (C i j)) (hE : ∀ i j, 0≤v (E i j))
    (hL : ∀ i j, 0≤v (L i j))
    (hG : ∀ i j, (1 : WithTop ℤ)≤v ((G-G') i j))
    (hC₁ : ∀ i j, (1 : WithTop ℤ)≤v ((C₁-C₁') i j))
    (hB : ∀ i j, (1 : WithTop ℤ)≤v ((B-B') i j))
    (hL₁ : ∀ i j, (1 : WithTop ℤ)≤v ((L₁-L₁') i j)) :
    ∀ i j, (1 : WithTop ℤ)≤v (((G-C₁*E*L-C*(E*L₁-E*B*E*L))-
      (G'-C₁'*E*L-C*(E*L₁'-E*B'*E*L))) i j) := by
  have hCE : ∀ i j, 0≤v ((C*E) i j) := edgeFar_matrix_mul_bound v 0 C E hC hE
  have hCT : ∀ i j, (1 : WithTop ℤ)≤v (((C₁-C₁')*E*L) i j) :=
    edgeFar_matrix_mul_bound v 1 ((C₁-C₁')*E) L
      (edgeFar_matrix_mul_bound v 1 (C₁-C₁') E hC₁ hE) hL
  have hLT : ∀ i j, (1 : WithTop ℤ)≤v ((C*E*(L₁-L₁')) i j) :=
    edgeFar_matrix_mul_bound_left v 1 (C*E) (L₁-L₁') hCE hL₁
  have hBT : ∀ i j, (1 : WithTop ℤ)≤v ((C*E*(B-B')*E*L) i j) :=
    edgeFar_matrix_mul_bound v 1 (C*E*(B-B')*E) L
      (edgeFar_matrix_mul_bound v 1 (C*E*(B-B')) E
        (edgeFar_matrix_mul_bound_left v 1 (C*E) (B-B') hCE hB) hE) hL
  have he : (G-C₁*E*L-C*(E*L₁-E*B*E*L))-(G'-C₁'*E*L-C*(E*L₁'-E*B'*E*L)) =
      (G-G')-(C₁-C₁')*E*L-C*E*(L₁-L₁')+C*E*(B-B')*E*L := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  intro i j
  rw [he,Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply]
  exact (le_min (v.map_le_sub (v.map_le_sub (hG i j) (hCT i j)) (hLT i j))
    (hBT i j)).trans (v.map_add _ _)

#print axioms edgeFar_localFirst_congr


private theorem edgeFar_PivotEntry_leading_residue (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I J : ArmHigherResidueCell) (i j : ℕ)
    (hSupport : armHigherStructuredSupport D) (hx : 0<x)
    (hI0 : 0≤armHigherCellMid I) (hI1 : armHigherCellMid I<x)
    (hJ0 : 0≤armHigherCellMid J) (hJ1 : armHigherCellMid J<x) :
    armHigherPivotEntry D M u x Q I false i j =
      armHigherPivotEntry D M u x Q J false i j := by
  have hh (k : ℕ) (derivative : Bool) := armHigherPrefix_leading_residue D M u k derivative
    hSupport hx hI0 hI1 hJ0 hJ1
  by_cases hij : i=j
  · subst j
    simp only [armHigherPivotEntry,ite_true]
    rw [hh i true]
  · simp only [armHigherPivotEntry,hij,ite_false]
    rw [hh j false,hh i false]

private theorem edgeFarNativeLeadingLoad_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p w : ℕ) (r : ℚ) (hSupport : armHigherStructuredSupport D)
    (hn : 0<n) (hp : 0<p) (hr0 : 0≤r) (hr1 : r<(p:ℚ)/n) :
    armHigherNativeLeadingLoad D M n p w =
      armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) r (w/p) false false := by
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  apply armHigherPrefix_leading_residue D M (p%armConductor D) (w/p) false hSupport
    (div_pos (by exact_mod_cast hp) hnQ)
    (div_nonneg (Nat.cast_nonneg _) hnQ.le)
    ((div_lt_div_iff_of_pos_right hnQ).mpr (by exact_mod_cast Nat.mod_lt w hp)) hr0 hr1

private theorem edgeFarNativeLeadingEntry_eq {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) (w t : ℕ) (I : ArmHigherResidueCell)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hres : w%p=t%p) (hI0 : 0≤armHigherCellMid I) (hI1 : armHigherCellMid I<(p:ℚ)/n) :
    armHigherNativeLeadingEntry D M n p Q z w t =
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false (w/p) (t/p)).eval₂
        (algebraMap ℚ K) z := by
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  rw [armHigherNativeLeadingEntry,if_pos hres]
  congr 1
  apply edgeFar_PivotEntry_leading_residue D M (p%armConductor D) ((p:ℚ)/n) Q
    (armHigherAmbientPointCell n (w%p)) I (w/p) (t/p) hSupport
    (div_pos (by exact_mod_cast hp) hnQ)
  · rw [ambient_point_mid]
    exact div_nonneg (Nat.cast_nonneg _) hnQ.le
  · rw [ambient_point_mid]
    exact (div_lt_div_iff_of_pos_right hnQ).mpr (by exact_mod_cast Nat.mod_lt w hp)
  · exact hI0
  · exact hI1

private theorem edgeFarNativeNode_period (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hp : 0<p) (side : Bool)
    (a : Fin (Q.principalPeriods+m) × Fin p) :
    armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a/p =
      (armHigherFoldResiduePeriods Q.principalPeriods m ((n+armModeMoveAt M n 1)%2 == 0)
        a.2.val side).getD a.1.val 0 := by
  rw [armHigherFoldResidueNode_div Q.principalPeriods m p _ side hp a]
  exact (List.getD_eq_get _ 0 _).symm

#print axioms edgeFar_PivotEntry_leading_residue
#print axioms edgeFarNativeLeadingLoad_eq
#print axioms edgeFarNativeLeadingEntry_eq
#print axioms edgeFarNativeNode_period


private def edgeFarNativeOrientation (M : TranslatedArmMode) (n ω : ℕ) : Bool :=
  (ω%2 == 0) != ((n+armModeMoveAt M n 1)%2 == 0)

private def edgeFarReferenceCell (n p : ℕ) : ArmHigherResidueCell := ⟨0,(p:ℚ)/n⟩

private noncomputable def edgeFarReferenceLeadingBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (b : Bool) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K :=
  fun i j => (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q
    (edgeFarReferenceCell n p) false
    ((armHigherPivotPeriods Q b).1.getD i.val 0)
    ((armHigherPivotPeriods Q b).2.getD j.val 0)).eval₂ (algebraMap ℚ K) z

private noncomputable def edgeFarReferenceLeadingLoad {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (b side : Bool) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K :=
  fun i k => if k=0 then 1 else
    (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n)
      (armHigherCellMid (edgeFarReferenceCell n p))
      ((if side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2).getD i.val 0)
      false false : K)

private theorem edgeFarNativePeriods_eq (M : TranslatedArmMode) (n : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (ω : ℕ) (side : Bool) :
    armHigherFoldResiduePeriods Q.principalPeriods m ((n+armModeMoveAt M n 1)%2 == 0) ω side =
      (if side then (armHigherPivotPeriods Q (edgeFarNativeOrientation M n ω)).1 else
        (armHigherPivotPeriods Q (edgeFarNativeOrientation M n ω)).2) := by
  simp only [armHigherFoldResiduePeriods,edgeFarNativeOrientation,armHigherPivotPeriods,hEven]

private theorem edgeFarReference_mid_bounds (n p : ℕ) (hn : 0<n) (hp : 0<p) :
    0≤armHigherCellMid (edgeFarReferenceCell n p) ∧
      armHigherCellMid (edgeFarReferenceCell n p)<(p:ℚ)/n := by
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  dsimp only [edgeFarReferenceCell,armHigherCellMid]
  constructor <;> linarith only [hx]

private theorem edgeFarNativeLeadingBlock_eq {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) :
    (fun a b : Fin (Q.principalPeriods+m) × Fin p =>
      armHigherNativeLeadingEntry D M n p Q z
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a)
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false b)) =
      Matrix.blockDiagonal (fun ω : Fin p =>
        edgeFarReferenceLeadingBlock D M n p Q m z (edgeFarNativeOrientation M n ω.val)) := by
  funext a b
  rcases a with ⟨i,ω⟩
  rcases b with ⟨j,ν⟩
  rw [Matrix.blockDiagonal_apply]
  by_cases hων : ω=ν
  · subst ν
    rw [if_pos rfl]
    have hr :
        armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true (i,ω)%p =
        armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false (j,ω)%p := by
      rw [armHigherFoldResidueNode_mod,armHigherFoldResidueNode_mod]
    rw [edgeFarNativeLeadingEntry_eq D M n p Q z _ _ (edgeFarReferenceCell n p) hSupport hn hp hr
      (edgeFarReference_mid_bounds n p hn hp).1 (edgeFarReference_mid_bounds n p hn hp).2]
    rw [edgeFarNativeNode_period M n p Q m hp true,edgeFarNativeNode_period M n p Q m hp false]
    rw [edgeFarNativePeriods_eq M n Q m hEven ω.val true,
      edgeFarNativePeriods_eq M n Q m hEven ω.val false]
    rfl
  · rw [if_neg hων]
    simp only [armHigherNativeLeadingEntry,armHigherFoldResidueNode_mod]
    rw [if_neg (by intro h; exact hων (Fin.ext h))]

private theorem edgeFarReferenceLeadingBlock_flip {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) :
    edgeFarReferenceLeadingBlock D M n p Q m z true =
      (edgeFarReferenceLeadingBlock D M n p Q m z false).transpose := by
  ext i j
  have hf := armHigherFoldPeriods_flip Q false
  simp only [Bool.not_false] at hf
  simp only [edgeFarReferenceLeadingBlock,Matrix.transpose_apply,hf]
  rw [armHigherFoldEntry_symm]

private theorem edgeFarReferenceLeadingLoad_flip {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (side : Bool) :
    edgeFarReferenceLeadingLoad (K := K) D M n p Q m true side =
      edgeFarReferenceLeadingLoad D M n p Q m false (!side) := by
  have hf := armHigherFoldPeriods_flip Q false
  simp only [Bool.not_false] at hf
  ext i k
  cases side <;> simp only [edgeFarReferenceLeadingLoad,hf,ite_true,ite_false,Bool.not_false,Bool.not_true,Bool.false_eq_true]

#print axioms edgeFarNativeLeadingBlock_eq
#print axioms edgeFarReferenceLeadingBlock_flip
#print axioms edgeFarReferenceLeadingLoad_flip


private noncomputable def edgeFarNativeLeadingLoadBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (side : Bool) (ω : Fin p) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K :=
  fun i k => if k=0 then 1 else
    (armHigherNativeLeadingLoad D M n p
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side (i,ω)) : K)

private noncomputable def edgeFarNativeFirstLoadBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (side : Bool) (ω : Fin p) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K :=
  fun i k => if k=0 then 0 else
    armHigherNativeFirstLoad D M n p
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side (i,ω))

private noncomputable def edgeFarNativeFirstBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (ω : Fin p) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K :=
  fun i j => armHigherNativeFirstEntry D M n p Q z
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true (i,ω))
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false (j,ω))

private theorem edgeFarNativeLeadingLoadBlock_eq {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (side : Bool) (ω : Fin p) :
    edgeFarNativeLeadingLoadBlock (K := K) D M n p Q m side ω =
      edgeFarReferenceLeadingLoad D M n p Q m (edgeFarNativeOrientation M n ω.val) side := by
  ext i k
  simp only [edgeFarNativeLeadingLoadBlock,edgeFarReferenceLeadingLoad]
  by_cases hk : k=0
  · simp only [hk,ite_true]
  · simp only [hk,ite_false]
    rw [edgeFarNativeLeadingLoad_eq D M n p _ (armHigherCellMid (edgeFarReferenceCell n p))
      hSupport hn hp (edgeFarReference_mid_bounds n p hn hp).1 (edgeFarReference_mid_bounds n p hn hp).2]
    rw [edgeFarNativeNode_period M n p Q m hp side,
      edgeFarNativePeriods_eq M n Q m hEven ω.val side]

private noncomputable def edgeFarReferenceGram {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (b : Bool) : Matrix (Fin 2) (Fin 2) K :=
  (edgeFarReferenceLeadingLoad D M n p Q m b false).transpose*
    (edgeFarReferenceLeadingBlock D M n p Q m z b)⁻¹*
      edgeFarReferenceLeadingLoad D M n p Q m b true

private theorem edgeFarReferenceGram_flip {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) :
    edgeFarReferenceGram D M n p Q m z true=(edgeFarReferenceGram D M n p Q m z false).transpose := by
  unfold edgeFarReferenceGram
  rw [edgeFarReferenceLeadingLoad_flip D M n p Q m false,
    edgeFarReferenceLeadingLoad_flip D M n p Q m true,edgeFarReferenceLeadingBlock_flip]
  exact edgeFarGram_transpose _ _ _

private theorem edgeFarNativeGram_orientation {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (ω : Fin p) :
    (edgeFarNativeLeadingLoadBlock D M n p Q m false ω).transpose*
        (edgeFarReferenceLeadingBlock D M n p Q m z (edgeFarNativeOrientation M n ω.val))⁻¹*
        edgeFarNativeLeadingLoadBlock D M n p Q m true ω =
      if edgeFarNativeOrientation M n ω.val then
        (edgeFarReferenceGram D M n p Q m z false).transpose else
        edgeFarReferenceGram D M n p Q m z false := by
  rw [edgeFarNativeLeadingLoadBlock_eq D M n p Q m hEven hSupport hn hp false,
    edgeFarNativeLeadingLoadBlock_eq D M n p Q m hEven hSupport hn hp true]
  change edgeFarReferenceGram D M n p Q m z (edgeFarNativeOrientation M n ω.val)=_
  cases hb : edgeFarNativeOrientation M n ω.val <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,edgeFarReferenceGram_flip]

private theorem edgeFarNativeFirstBlocks_eq {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) :
    (fun a b : Fin (Q.principalPeriods+m) × Fin p => armHigherNativeFirstEntry D M n p Q z
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a)
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false b)) =
      edgeFarFirstBlocks (edgeFarNativeFirstBlock D M n p Q m z)
        (edgeFarNativeLeadingLoadBlock D M n p Q m true)
        (edgeFarNativeLeadingLoadBlock D M n p Q m false)
        (fun ω ν : Fin p => ((ν.val:K)-(ω.val:K))⁻¹) !![0,1;-1,0] := by
  funext a b
  rcases a with ⟨i,ω⟩
  rcases b with ⟨j,ν⟩
  by_cases hων : ω=ν
  · subst ν
    simp only [edgeFarFirstBlocks,ite_true,edgeFarNativeFirstBlock]
  · have hval : ω.val≠ν.val := by intro h; exact hων (Fin.ext h)
    simp [armHigherNativeFirstEntry,armHigherFoldResidueNode_mod,edgeFarFirstBlocks,
      hων,hval,edgeFarNativeLeadingLoadBlock,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.transpose_apply,div_eq_mul_inv]
    <;> ring

#print axioms edgeFarNativeLeadingLoadBlock_eq
#print axioms edgeFarReferenceGram_flip
#print axioms edgeFarNativeGram_orientation
#print axioms edgeFarNativeFirstBlocks_eq


set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarOffResidue_field_scalar_error {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (hP : v (p:K)=1) (hp : 3≤p) (w : ZMod p) (orientation : ZMod p → Bool)
    (U : Matrix (Fin 2) (Fin 2) K) (G : Matrix (Fin 1) (Fin 2) K)
    (hU : ∀ i j, 0≤v (U i j)) (hG : ∀ i j, 0≤v (G i j))
    (hInv : ∀ r : ZMod p, 0≤v (((r.val:K)-(w.val:K))⁻¹)) :
    ∃ a : K, 0≤v a ∧ ∀ i j, (1 : WithTop ℤ)≤v
      (((∑ r : ZMod p, (((r.val:K)-(w.val:K))⁻¹) •
        (G*(!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) K)*
          (if orientation r then U.transpose else U)))-a • G) i j) := by
  classical
  let S := edgeFarIntegerRing v
  let f : S →+* K := S.subtype
  let US : Matrix (Fin 2) (Fin 2) S := fun i j => ⟨U i j,hU i j⟩
  let GS : Matrix (Fin 1) (Fin 2) S := fun i j => ⟨G i j,hG i j⟩
  let JS : Matrix (Fin 2) (Fin 2) S := !![0,1;-1,0]
  let cS : ZMod p → S := fun r => Classical.choose
    (edgeFarResidue_inverse_natDiff v r.val w.val (hInv r))
  have hcK (r : ZMod p) : f (cS r)=((r.val:K)-(w.val:K))⁻¹ :=
    (Classical.choose_spec (edgeFarResidue_inverse_natDiff v r.val w.val (hInv r))).1
  have hcR (r : ZMod p) : IsLocalRing.residue S (cS r)=
      ((r.val : IsLocalRing.ResidueField S)-(w.val : IsLocalRing.ResidueField S))⁻¹ :=
    (Classical.choose_spec (edgeFarResidue_inverse_natDiff v r.val w.val (hInv r))).2
  obtain ⟨aS,haS⟩ := edgeFarOffResidue_projection_lift v p hP hp w orientation US GS cS hcR
  let MS : ZMod p → Matrix (Fin 1) (Fin 2) S := fun r =>
    cS r • (GS*JS*(if orientation r then US.transpose else US))
  have hUmap : US.map f=U := by ext i j; rfl
  have hGmap : GS.map f=G := by ext i j; rfl
  have hJmap : JS.map f=(!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [JS,f]
  have hOrient (r : ZMod p) : (if orientation r then US.transpose else US).map f =
      (if orientation r then U.transpose else U) := by
    cases ho : orientation r <;> simp only [ho,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_map,hUmap]
  have hsum : (∑ r : ZMod p, MS r).map f=∑ r : ZMod p, (MS r).map f :=
    map_sum f.toAddMonoidHom.mapMatrix _ _
  have hMap : ((∑ r : ZMod p, MS r)-aS • GS).map f =
      (∑ r : ZMod p, (((r.val:K)-(w.val:K))⁻¹) •
        (G*(!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) K)*
          (if orientation r then U.transpose else U)))-f aS • G := by
    rw [Matrix.map_sub f (map_sub f),hsum,Matrix.map_smul' f aS GS (map_mul f),hGmap]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    dsimp only [MS]
    rw [Matrix.map_smul' f (cS r) _ (map_mul f)]
    simp only [Matrix.map_mul,hGmap,hJmap,hOrient,hcK]
  refine ⟨f aS,aS.property,?_⟩
  intro i j
  have hh := haS i j
  change (1 : WithTop ℤ)≤v (f (((∑ r : ZMod p,MS r)-aS • GS) i j)) at hh
  have hm := congrArg (fun B => B i j) hMap
  change f (((∑ r : ZMod p,MS r)-aS • GS) i j)=_ at hm
  rwa [hm] at hh

#print axioms edgeFarOffResidue_field_scalar_error


private theorem edgeFarOffResidue_fin_scalar_error {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (hP : v (p:K)=1) (hp : 3≤p) (w : Fin p) (orientation : Fin p → Bool)
    (U : Matrix (Fin 2) (Fin 2) K) (G : Matrix (Fin 1) (Fin 2) K)
    (hU : ∀ i j, 0≤v (U i j)) (hG : ∀ i j, 0≤v (G i j))
    (hInv : ∀ r : Fin p, 0≤v (((r.val:K)-(w.val:K))⁻¹)) :
    ∃ a : K, 0≤v a ∧ ∀ i j, (1 : WithTop ℤ)≤v
      (((∑ r : Fin p, (((r.val:K)-(w.val:K))⁻¹) •
        (G*(!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) K)*
          (if orientation r then U.transpose else U)))-a • G) i j) := by
  cases p with
  | zero => omega
  | succ p => exact edgeFarOffResidue_field_scalar_error v (p+1) hP hp w orientation U G hU hG hInv

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_globalFirst_scalar_error {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hP : v (p:K)=1) (hp : 3≤p) (w : Fin p) (orientation : Fin p → Bool)
    (g g₁ : Matrix (Fin 1) (Fin 2) K) (C C₁ : Matrix (Fin 1) (Fin n) K)
    (E B : Fin p → Matrix (Fin n) (Fin n) K)
    (L R L₁ : Fin p → Matrix (Fin n) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) K)
    (hGram : ∀ r, (R r).transpose*E r*L r=if orientation r then U.transpose else U)
    (hU : ∀ i j, 0≤v (U i j)) (hG : ∀ i j, 0≤v ((g-C*E w*L w) i j))
    (hInv : ∀ r : Fin p, 0≤v (((r.val:K)-(w.val:K))⁻¹)) :
    let c := fun r s : Fin p => ((s.val:K)-(r.val:K))⁻¹
    let J : Matrix (Fin 2) (Fin 2) K := !![0,1;-1,0]
    let T₀ := g-C*E w*L w
    let T₁ := g₁-C₁*E w*L w-C*(E w*L₁ w-E w*B w*E w*L w)
    let V₁ := g₁-edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))*
      Matrix.blockDiagonal E*edgeFarLoadBlocks L-
      edgeFarRowBlocks (fun r => if r=w then C else 0)*
        (Matrix.blockDiagonal E*edgeFarLoadBlocks L₁-
          Matrix.blockDiagonal E*edgeFarFirstBlocks B L R c J*Matrix.blockDiagonal E*edgeFarLoadBlocks L)
    ∃ a : K, 0≤v a ∧ ∀ i j, (1 : WithTop ℤ)≤v ((V₁-T₁-a • T₀) i j) := by
  let c := fun r s : Fin p => ((s.val:K)-(r.val:K))⁻¹
  let J : Matrix (Fin 2) (Fin 2) K := !![0,1;-1,0]
  let T₀ := g-C*E w*L w
  let T₁ := g₁-C₁*E w*L w-C*(E w*L₁ w-E w*B w*E w*L w)
  let S := ∑ r : Fin p, c w r • (T₀*J*(if orientation r then U.transpose else U))
  have hSum : (∑ r : Fin p, if r=w then 0 else c w r • (T₀*J*((R r).transpose*E r*L r)))=S := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases he : r=w
    · subst r
      simp [c]
    · simp only [he,ite_false,hGram]
  let V : Matrix (Fin 1) (Fin 2) K :=
    g₁-edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))*
      Matrix.blockDiagonal E*edgeFarLoadBlocks L-
      edgeFarRowBlocks (fun r => if r=w then C else 0)*
        (Matrix.blockDiagonal E*edgeFarLoadBlocks L₁-
          Matrix.blockDiagonal E*edgeFarFirstBlocks B L R c J*Matrix.blockDiagonal E*edgeFarLoadBlocks L)
  have hFirst := edgeFar_globalFirst_projection w g g₁ C C₁ E B L R L₁ c J
  change V=T₁-(∑ r : Fin p, if r=w then 0 else c w r • (T₀*J*((R r).transpose*E r*L r))) at hFirst
  rw [hSum] at hFirst
  change ∃ a : K, 0≤v a ∧ ∀ i j, (1 : WithTop ℤ)≤v ((V-T₁-a • T₀) i j)
  obtain ⟨a,ha,hError⟩ := edgeFarOffResidue_fin_scalar_error v p hP hp w orientation U T₀ hU hG hInv
  refine ⟨-a,?_,?_⟩
  · rw [AddValuation.map_neg]
    exact ha
  · intro i j
    have he : V-T₁-(-a) • T₀=-(S-a • T₀) := by rw [hFirst,neg_smul]; abel
    have hentry : (V-T₁-(-a) • T₀) i j=-((S-a • T₀) i j) :=
      congrArg (fun B : Matrix (Fin 1) (Fin 2) K => B i j) he
    rw [hentry,AddValuation.map_neg]
    exact hError i j
#print axioms edgeFarOffResidue_fin_scalar_error
#print axioms edgeFar_globalFirst_scalar_error


private noncomputable def edgeFarNativeFirstAugment {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (row col : ℕ × Bool) : K :=
  if row.2 || col.2 then 0 else armHigherNativeFirstEntry D M n p Q z row.1 col.1

private noncomputable def edgeFarNativeInitialLeading {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (row : ℕ × Bool) :
    Matrix (Fin 1) (Fin 2) K :=
  fun _ k => edgeFarLoad (fun w => (armHigherNativeLeadingLoad D M n p w : K)) row k

private noncomputable def edgeFarNativeInitialFirst {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (row : ℕ × Bool) :
    Matrix (Fin 1) (Fin 2) K :=
  fun _ k => if row.2 then 0 else if k=0 then 0 else armHigherNativeFirstLoad D M n p row.1

private theorem edgeFarNativeAugment_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (row col : ℕ × Bool)
    (hRaw : (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z row.1 col.1-
      armHigherNativeLeadingEntry D M n p Q z row.1 col.1-
      (p:K)*armHigherNativeFirstEntry D M n p Q z row.1 col.1)) :
    (2 : WithTop ℤ)≤v (edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row col-
      edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row col-
      (p:K)*edgeFarNativeFirstAugment D M n p Q z row col) := by
  rcases row with ⟨w,br⟩
  rcases col with ⟨t,bc⟩
  cases br <;> cases bc
  · exact hRaw
  all_goals simp [edgeFarAugment,edgeFarNativeFirstAugment]
set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeInitial_digits {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (row : ℕ × Bool) (hp : (p:K)≠0) :
    (fun (_ : Fin 1) k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k :
      Matrix (Fin 1) (Fin 2) K) =
      edgeFarNativeInitialLeading D M n p row+(p:K) • edgeFarNativeInitialFirst D M n p row := by
  ext i k
  change edgeFarLoad
    (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k =
    edgeFarLoad (fun w => (armHigherNativeLeadingLoad D M n p w : K)) row k +
      (p:K)*(if row.2 then 0 else if k=0 then 0 else armHigherNativeFirstLoad D M n p row.1)
  rcases row with ⟨w,br⟩
  cases br
  · by_cases hk : k=0
    · simp [edgeFarLoad,edgeFarNativeInitialLeading,edgeFarNativeInitialFirst,hk]
    · simp only [edgeFarLoad,edgeFarNativeInitialLeading,edgeFarNativeInitialFirst,
        Bool.false_eq_true,ite_false,hk,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact armHigherNativeLoad_digits D M n p w hp
  · simp [edgeFarLoad,edgeFarNativeInitialLeading,edgeFarNativeInitialFirst]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeRowLeading_support {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) (row : ℕ × Bool)
    (ω : Fin p) (hω : row.1%p=ω.val) :
    (fun (_ : Fin 1) a => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a,false) :
      Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K) =
      edgeFarRowBlocks (fun ν : Fin p => if ν=ω then
        (fun (_ : Fin 1) j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row
          (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side (j,ω),false) :
          Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K) else 0) := by
  ext i ⟨j,ν⟩
  by_cases hν : ν=ω
  · subst ν
    simp only [edgeFarRowBlocks,ite_true]
  · have hval : ω.val≠ν.val := by intro h; exact hν (Fin.ext h.symm)
    have hres : row.1%p≠armHigherFoldResidueNode Q.principalPeriods m p
        ((n+armModeMoveAt M n 1)%2 == 0) side (j,ν)%p := by
      rw [hω,armHigherFoldResidueNode_mod]
      exact hval
    have hnode : row.1≠armHigherFoldResidueNode Q.principalPeriods m p
        ((n+armModeMoveAt M n 1)%2 == 0) side (j,ν) :=
      fun h => hres (congrArg (fun a : ℕ => a%p) h)
    rcases row with ⟨w,br⟩
    cases br <;> simp [edgeFarRowBlocks,hν,edgeFarAugment,armHigherNativeLeadingEntry,hres,hnode]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeRowFirst_blocks {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) (row : ℕ × Bool)
    (ω : Fin p) (hω : row.1%p=ω.val) :
    (fun (_ : Fin 1) a => edgeFarNativeFirstAugment D M n p Q z row
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a,false) :
      Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K) =
      edgeFarRowBlocks (fun ν : Fin p => if ν=ω then
        (fun (_ : Fin 1) j => edgeFarNativeFirstAugment D M n p Q z row
          (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side (j,ω),false) :
          Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K) else
        (((ν.val:K)-(ω.val:K))⁻¹) • (edgeFarNativeInitialLeading D M n p row*
          (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) K)*
            (edgeFarNativeLeadingLoadBlock D M n p Q m side ν).transpose)) := by
  ext i ⟨j,ν⟩
  by_cases hν : ν=ω
  · subst ν
    simp only [edgeFarRowBlocks,ite_true]
  · have hval : ω.val≠ν.val := by intro h; exact hν (Fin.ext h.symm)
    have hres : row.1%p≠armHigherFoldResidueNode Q.principalPeriods m p
        ((n+armModeMoveAt M n 1)%2 == 0) side (j,ν)%p := by
      rw [hω,armHigherFoldResidueNode_mod]
      exact hval
    rcases row with ⟨w,br⟩
    cases br <;>
      simp [edgeFarRowBlocks,hν,hval,edgeFarNativeFirstAugment,armHigherNativeFirstEntry,hres,
        armHigherFoldResidueNode_mod,hω,edgeFarNativeInitialLeading,edgeFarNativeLeadingLoadBlock,
        edgeFarLoad,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,div_eq_mul_inv]
    <;> ring

#print axioms edgeFarNativeAugment_digits
#print axioms edgeFarNativeInitial_digits
#print axioms edgeFarNativeRowLeading_support
#print axioms edgeFarNativeRowFirst_blocks

private theorem edgeFarProjection_digits_finite {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {m k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (P : K)
    (A A₀ A₁ E₀ : Matrix ι ι K)
    (C C₀ C₁ : Matrix (Fin m) ι K)
    (L L₀ L₁ : Matrix ι (Fin k) K)
    (G G₀ G₁ : Matrix (Fin m) (Fin k) K)
    (hP : v P = 1) (hunit : IsUnit A.det) (hLeft : E₀ * A₀ = 1)
    (hE₀ : ∀ i j, 0 ≤ v (E₀ i j)) (hA₁ : ∀ i j, 0 ≤ v (A₁ i j))
    (hInv : ∀ i j, 0 ≤ v (A⁻¹ i j))
    (hC₀ : ∀ i j, 0 ≤ v (C₀ i j)) (hC₁ : ∀ i j, 0 ≤ v (C₁ i j))
    (hL₀ : ∀ i j, 0 ≤ v (L₀ i j)) (hL₁ : ∀ i j, 0 ≤ v (L₁ i j))
    (hADigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((A - A₀ - P • A₁) i j))
    (hCDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((C - C₀ - P • C₁) i j))
    (hLDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((L - L₀ - P • L₁) i j))
    (hGDigits : ∀ i j, (2 : WithTop ℤ) ≤ v ((G - G₀ - P • G₁) i j)) :
    ∀ i j, (2 : WithTop ℤ) ≤ v (((G - C * A⁻¹ * L) -
      (G₀ - C₀ * E₀ * L₀) - P •
      (G₁ - C₁ * E₀ * L₀ - C₀ * (E₀ * L₁ - E₀ * A₁ * E₀ * L₀))) i j) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hUnit' : IsUnit (A.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hunit
  have hLeft' : E₀.submatrix e e*A₀.submatrix e e=1 := by
    rw [Matrix.submatrix_mul_equiv,hLeft,Matrix.submatrix_one_equiv]
  have hInv' : ∀ i j, 0≤v ((A.submatrix e e)⁻¹ i j) := by
    rw [Matrix.inv_submatrix_equiv]
    exact fun i j => hInv (e i) (e j)
  have hh := armHigherProjection_digits v P (A.submatrix e e) (A₀.submatrix e e)
    (A₁.submatrix e e) (E₀.submatrix e e) (C.submatrix id e) (C₀.submatrix id e)
    (C₁.submatrix id e) (L.submatrix e id) (L₀.submatrix e id) (L₁.submatrix e id)
    G G₀ G₁ hP hUnit' hLeft' (fun i j => hE₀ (e i) (e j))
    (fun i j => hA₁ (e i) (e j)) hInv' (fun i j => hC₀ i (e j))
    (fun i j => hC₁ i (e j)) (fun i j => hL₀ (e i) j) (fun i j => hL₁ (e i) j)
    (fun i j => hADigits (e i) (e j)) (fun i j => hCDigits i (e j))
    (fun i j => hLDigits (e i) j) hGDigits
  simpa only [Matrix.mul_sub,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_sub,Matrix.submatrix_add,Matrix.submatrix_smul,
    Matrix.submatrix_id_id] using hh
#print axioms edgeFarProjection_digits_finite

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_blockProjection_scalar_digits {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hp : 3≤p) (hP : v (p:K)=1) (w : Fin p) (orientation : Fin p → Bool)
    (A : Matrix (Fin n × Fin p) (Fin n × Fin p) K)
    (Cactual : Matrix (Fin 1) (Fin n × Fin p) K)
    (Lactual : Matrix (Fin n × Fin p) (Fin 2) K) (gactual : Matrix (Fin 1) (Fin 2) K)
    (B B₁ : Fin p → Matrix (Fin n) (Fin n) K)
    (L R L₁ : Fin p → Matrix (Fin n) (Fin 2) K)
    (g g₁ : Matrix (Fin 1) (Fin 2) K) (C C₁ : Matrix (Fin 1) (Fin n) K)
    (U : Matrix (Fin 2) (Fin 2) K)
    (hUnit : IsUnit A.det) (hBUnit : ∀ r, IsUnit (B r).det)
    (hInv : ∀ i j, 0≤v (A⁻¹ i j))
    (hE : ∀ r i j, 0≤v ((B r)⁻¹ i j))
    (hg : ∀ i j, 0≤v (g i j)) (hC : ∀ i j, 0≤v (C i j))
    (hL : ∀ r i j, 0≤v (L r i j))
    (hU : ∀ i j, 0≤v (U i j))
    (hGram : ∀ r, (R r).transpose*(B r)⁻¹*L r=if orientation r then U.transpose else U)
    (hWeights : ∀ r : Fin p, 0≤v (((r.val:K)-(w.val:K))⁻¹)) :
    let E := fun r => (B r)⁻¹
    let c := fun r s : Fin p => ((s.val:K)-(r.val:K))⁻¹
    let J : Matrix (Fin 2) (Fin 2) K := !![0,1;-1,0]
    let A₀ := Matrix.blockDiagonal B
    let A₁ := edgeFarFirstBlocks B₁ L R c J
    let C₀ := edgeFarRowBlocks (fun r => if r=w then C else 0)
    let Cglobal₁ := edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))
    let L₀ := edgeFarLoadBlocks L
    let Lglobal₁ := edgeFarLoadBlocks L₁
    (∀ i j, 0≤v (A₁ i j)) → (∀ i j, 0≤v (Cglobal₁ i j)) →
    (∀ i j, 0≤v (Lglobal₁ i j)) →
    (∀ i j, (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) i j)) →
    (∀ i j, (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • Cglobal₁) i j)) →
    (∀ i j, (2 : WithTop ℤ)≤v ((Lactual-L₀-(p:K) • Lglobal₁) i j)) →
    (∀ i j, (2 : WithTop ℤ)≤v ((gactual-g-(p:K) • g₁) i j)) →
    ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
      (((gactual-Cactual*A⁻¹*Lactual)-(g-C*E w*L w)-
        (p:K) • (g₁-C₁*E w*L w-C*(E w*L₁ w-E w*B₁ w*E w*L w)+a • (g-C*E w*L w))) i j) := by
  dsimp only
  intro hA₁ hC₁ hL₁ hADigits hCDigits hLDigits hgDigits
  let E := fun r => (B r)⁻¹
  let c := fun r s : Fin p => ((s.val:K)-(r.val:K))⁻¹
  let J : Matrix (Fin 2) (Fin 2) K := !![0,1;-1,0]
  let C₀ := edgeFarRowBlocks (fun r => if r=w then C else 0)
  let Cglobal₁ := edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))
  let A₁ := edgeFarFirstBlocks B₁ L R c J
  let T₀ := g-C*E w*L w
  let T₁ := g₁-C₁*E w*L w-C*(E w*L₁ w-E w*B₁ w*E w*L w)
  let V₁ := g₁-Cglobal₁*Matrix.blockDiagonal E*edgeFarLoadBlocks L-
    C₀*(Matrix.blockDiagonal E*edgeFarLoadBlocks L₁-
      Matrix.blockDiagonal E*A₁*Matrix.blockDiagonal E*edgeFarLoadBlocks L)
  have hC₀ : ∀ i j, 0≤v (C₀ i j) := by
    intro i j
    change 0≤v ((if j.2=w then C else 0) i j.1)
    split_ifs
    · exact hC i j.1
    · simp
  have hE₀ : ∀ i j, 0≤v (Matrix.blockDiagonal E i j) := by
    intro i j
    simp only [Matrix.blockDiagonal_apply]
    split_ifs
    · exact hE _ _ _
    · simp
  have hL₀ : ∀ i j, 0≤v (edgeFarLoadBlocks L i j) := fun i j => hL i.2 i.1 j
  have hProjection := edgeFarProjection_digits_finite v (p:K) A (Matrix.blockDiagonal B) A₁
    (Matrix.blockDiagonal E) Cactual C₀ Cglobal₁ Lactual (edgeFarLoadBlocks L)
    (edgeFarLoadBlocks L₁) gactual g g₁ hP hUnit (edgeFarBlockInverse_left B hBUnit)
    hE₀ hA₁ hInv hC₀ hC₁ hL₀ hL₁ hADigits hCDigits hLDigits hgDigits
  have hSupported : C₀*Matrix.blockDiagonal E*edgeFarLoadBlocks L=C*E w*L w :=
    edgeFar_supportedProjection w C E L
  change ∀ i j, (2 : WithTop ℤ)≤v
    (((gactual-Cactual*A⁻¹*Lactual)-(g-C₀*Matrix.blockDiagonal E*edgeFarLoadBlocks L)-(p:K) • V₁) i j) at hProjection
  rw [hSupported] at hProjection
  have hT₀ : ∀ i j, 0≤v (T₀ i j) := by
    intro i j
    exact v.map_le_sub (hg i j)
      (edgeFar_matrix_mul_bound v 0 (C*E w) (L w)
        (edgeFar_matrix_mul_bound v 0 C (E w) hC (hE w)) (hL w) i j)
  obtain ⟨a,ha,hScalar⟩ := edgeFar_globalFirst_scalar_error v p hP hp w orientation
    g g₁ C C₁ E B₁ L R L₁ U hGram hU hT₀ hWeights
  refine ⟨a,ha,?_⟩
  intro i j
  have hh := edgeFar_correctFirst v (p:K) ((gactual-Cactual*A⁻¹*Lactual) i j)
    (T₀ i j) (V₁ i j) ((T₁+a • T₀) i j) hP (hProjection i j) ?_
  · exact hh
  · change (1 : WithTop ℤ)≤v ((V₁-(T₁+a • T₀)) i j)
    rw [sub_add_eq_sub_sub]
    exact hScalar i j
#print axioms edgeFar_blockProjection_scalar_digits
private theorem edgeFarNativeAmbient_symm {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (z : K) (hSupport : armHigherStructuredSupport D) (w t : ℕ) :
    armHigherBorderedAmbient D M n p Q z w t=armHigherBorderedAmbient D M n p Q z t w := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport,
    armHigherBorderedAmbient_prefix D M n p Q z hSupport]
  by_cases h : w=t
  · subst t; rfl
  · simp only [h,Ne.symm h,ite_false]
    congr 2
    rw [show (w:ℚ)-t=-((t:ℚ)-w) by ring,div_neg,← neg_div,neg_sub]

private theorem edgeFarNativeLeadingEntry_symm {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (z : K) (w t : ℕ) :
    armHigherNativeLeadingEntry D M n p Q z w t=armHigherNativeLeadingEntry D M n p Q z t w := by
  by_cases h : w%p=t%p
  · rw [armHigherNativeLeadingEntry,if_pos h,armHigherNativeLeadingEntry,if_pos h.symm]
    rw [h,armHigherFoldEntry_symm D M (p%armConductor D) ((p:ℚ)/n) Q
      (armHigherAmbientPointCell n (t%p)) false (w/p) (t/p)]
  · simp only [armHigherNativeLeadingEntry,h,Ne.symm h,ite_false]

private theorem edgeFarNativeFirstEntry_symm {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (z : K) (hSupport : armHigherStructuredSupport D) (w t : ℕ) :
    armHigherNativeFirstEntry D M n p Q z w t=armHigherNativeFirstEntry D M n p Q z t w := by
  by_cases h : w%p=t%p
  · rw [armHigherNativeFirstEntry,if_pos h,armHigherNativeFirstEntry,if_pos h.symm]
    rw [edgeFarNativeAmbient_symm D M n p Q z hSupport w t,
      edgeFarNativeLeadingEntry_symm D M n p Q z w t]
  · simp only [armHigherNativeFirstEntry,h,Ne.symm h,ite_false]
    rw [show (((w%p:ℕ):K)-((t%p:ℕ):K))=-(((t%p:ℕ):K)-((w%p:ℕ):K)) by ring,
      div_neg,← neg_div,neg_sub]

private theorem edgeFarNativeWeight_integral {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hpv : PAdicVal v p) (w r : Fin p) :
    0≤v (((r.val:K)-(w.val:K))⁻¹) := by
  by_cases h : w=r
  · subst r; simp
  · have hResidue : w.val%p≠r.val%p := by
      simpa only [Nat.mod_eq_of_lt w.isLt,Nat.mod_eq_of_lt r.isLt] using
        (show w.val≠r.val from fun he => h (Fin.ext he))
    rw [AddValuation.map_inv,ambient_node_unit v hpv w.val r.val hResidue]
    simp
#print axioms edgeFarNativeAmbient_symm
#print axioms edgeFarNativeLeadingEntry_symm
#print axioms edgeFarNativeFirstEntry_symm
#print axioms edgeFarNativeWeight_integral

private theorem edgeFarRawCoefficients_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P x a b : K) (hP : v P=1)
    (hx : 0≤v x) (hLeading : (1 : WithTop ℤ)≤v (x-a))
    (hDigits : (2 : WithTop ℤ)≤v (x-a-P*b)) : 0≤v a ∧ 0≤v b := by
  refine ⟨edgeFar_integral_of_congr v x a hx hLeading,?_⟩
  exact edgeFar_integral_of_congr v ((x-a)/P) b
    (edgeFar_firstCoefficient_integral v P x a hP hLeading)
    (edgeFar_firstCoefficient_congr v P x a b hP hDigits)

private theorem edgeFarInverse_integral_finite {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : ∀ i j, 0≤v (A i j)) (hUnit : v A.det=0) :
    ∀ i j, 0≤v (A⁻¹ i j) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hh := armHigherBorderedInverse_integral v (A.submatrix e e)
    (fun i j => hA (e i) (e j)) (by rwa [Matrix.det_submatrix_equiv_self])
  rw [Matrix.inv_submatrix_equiv] at hh
  intro i j
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using hh (e.symm i) (e.symm j)

private theorem edgeFarUnit_of_value_zero {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : K) (hx : v x=0) : IsUnit x := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  rw [h,AddValuation.map_zero] at hx
  exact WithTop.top_ne_coe hx

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarGram_integral_of_orientation {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {n : ℕ} {ρ : Type*}
    (w : ρ) (orientation : ρ → Bool)
    (E : ρ → Matrix (Fin n) (Fin n) K) (L R : ρ → Matrix (Fin n) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) K)
    (hGram : ∀ r, (R r).transpose*E r*L r=if orientation r then U.transpose else U)
    (hE : ∀ r i j, 0≤v (E r i j)) (hL : ∀ r i j, 0≤v (L r i j))
    (hR : ∀ r i j, 0≤v (R r i j)) : ∀ i j, 0≤v (U i j) := by
  have hprod : ∀ i j, 0≤v (((R w).transpose*E w*L w) i j) :=
    edgeFar_matrix_mul_bound v 0 ((R w).transpose*E w) (L w)
      (edgeFar_matrix_mul_bound v 0 (R w).transpose (E w) (fun i j => hR w j i) (hE w)) (hL w)
  cases h : orientation w
  · simpa only [hGram,h,Bool.false_eq_true,ite_false] using hprod
  · intro i j
    simpa only [hGram,h,ite_true,Matrix.transpose_apply] using hprod j i
#print axioms edgeFarRawCoefficients_integral
#print axioms edgeFarInverse_integral_finite
#print axioms edgeFarGram_integral_of_orientation

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFar_rawBlockProjection_scalar_digits {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hp : 3≤p) (hP : v (p:K)=1) (w : Fin p) (orientation : Fin p → Bool)
    (A : Matrix (Fin n × Fin p) (Fin n × Fin p) K)
    (Cactual : Matrix (Fin 1) (Fin n × Fin p) K)
    (Lactual : Matrix (Fin n × Fin p) (Fin 2) K) (gactual : Matrix (Fin 1) (Fin 2) K)
    (B B₁ : Fin p → Matrix (Fin n) (Fin n) K)
    (L R L₁ : Fin p → Matrix (Fin n) (Fin 2) K)
    (g g₁ : Matrix (Fin 1) (Fin 2) K) (C C₁ : Matrix (Fin 1) (Fin n) K)
    (U : Matrix (Fin 2) (Fin 2) K)
    (hUnit : v A.det=0)
    (hR : ∀ r i j, 0≤v (R r i j))
    (hGram : ∀ r, (R r).transpose*(B r)⁻¹*L r=if orientation r then U.transpose else U)
    (hWeights : ∀ r : Fin p, 0≤v (((r.val:K)-(w.val:K))⁻¹)) :    let E := fun r => (B r)⁻¹
    let c := fun r s : Fin p => ((s.val:K)-(r.val:K))⁻¹
    let J : Matrix (Fin 2) (Fin 2) K := !![0,1;-1,0]
    let A₀ := Matrix.blockDiagonal B
    let A₁ := edgeFarFirstBlocks B₁ L R c J
    let C₀ := edgeFarRowBlocks (fun r => if r=w then C else 0)
    let Cglobal₁ := edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))
    let L₀ := edgeFarLoadBlocks L
    let Lglobal₁ := edgeFarLoadBlocks L₁
    (∀ i j, 0≤v (A i j) ∧ (1 : WithTop ℤ)≤v ((A-A₀) i j) ∧
      (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) i j)) →
    (∀ i j, 0≤v (Cactual i j) ∧ (1 : WithTop ℤ)≤v ((Cactual-C₀) i j) ∧
      (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • Cglobal₁) i j)) →
    (∀ i j, 0≤v (Lactual i j) ∧ (1 : WithTop ℤ)≤v ((Lactual-L₀) i j) ∧
      (2 : WithTop ℤ)≤v ((Lactual-L₀-(p:K) • Lglobal₁) i j)) →
    (∀ i j, 0≤v (gactual i j) ∧ (1 : WithTop ℤ)≤v ((gactual-g) i j) ∧
      (2 : WithTop ℤ)≤v ((gactual-g-(p:K) • g₁) i j)) →    ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
      (((gactual-Cactual*A⁻¹*Lactual)-(g-C*E w*L w)-
        (p:K) • (g₁-C₁*E w*L w-C*(E w*L₁ w-E w*B₁ w*E w*L w)+a • (g-C*E w*L w))) i j) := by
  dsimp only
  intro hA hCactual hLactual hgactual
  let E := fun r => (B r)⁻¹
  let c := fun r s : Fin p => ((s.val:K)-(r.val:K))⁻¹
  let J : Matrix (Fin 2) (Fin 2) K := !![0,1;-1,0]
  let C₀ := edgeFarRowBlocks (fun r => if r=w then C else 0)
  let Cglobal₁ := edgeFarRowBlocks (fun r => if r=w then C₁ else c w r • (g*J*(R r).transpose))
  let A₁ := edgeFarFirstBlocks B₁ L R c J
  have hB : ∀ r i j, 0≤v (B r i j) := by
    intro r i j
    have hh := edgeFar_integral_of_congr v (A (i,r) (j,r))
      (Matrix.blockDiagonal B (i,r) (j,r)) (hA _ _).1 (hA _ _).2.1
    simpa only [Matrix.blockDiagonal_apply_eq] using hh
  have hBUnit : ∀ r, v (B r).det=0 :=
    edgeFarBlockUnits_of_congr v A B (fun i j => (hA i j).1)
      (fun i j => (hA i j).2.1) hUnit
  have hE : ∀ r i j, 0≤v (E r i j) := fun r =>
    armHigherBorderedInverse_integral v (B r) (hB r) (hBUnit r)
  have hC : ∀ i j, 0≤v (C i j) := by
    intro i j
    have hh := edgeFar_integral_of_congr v (Cactual i (j,w)) (C₀ i (j,w))
      (hCactual _ _).1 (hCactual _ _).2.1
    simpa only [C₀,edgeFarRowBlocks,ite_true] using hh
  have hL : ∀ r i j, 0≤v (L r i j) := by
    intro r i j
    exact edgeFar_integral_of_congr v (Lactual (i,r) j) (L r i j)
      (hLactual _ _).1 (hLactual _ _).2.1
  have hg : ∀ i j, 0≤v (g i j) := fun i j => edgeFar_integral_of_congr v
    (gactual i j) (g i j) (hgactual i j).1 (hgactual i j).2.1
  have hU := edgeFarGram_integral_of_orientation v w orientation E L R U hGram hE hL hR
  apply edgeFar_blockProjection_scalar_digits v p hp hP w orientation A Cactual Lactual gactual
    B B₁ L R L₁ g g₁ C C₁ U (edgeFarUnit_of_value_zero v A.det hUnit)
    (fun r => edgeFarUnit_of_value_zero v (B r).det (hBUnit r))
    (edgeFarInverse_integral_finite v A (fun i j => (hA i j).1) hUnit)
    hE hg hC hL hU hGram hWeights
  · intro i j
    exact (edgeFarRawCoefficients_integral v (p:K) (A i j) (Matrix.blockDiagonal B i j)
      (A₁ i j) hP (hA i j).1 (hA i j).2.1 (hA i j).2.2).2
  · intro i j
    exact (edgeFarRawCoefficients_integral v (p:K) (Cactual i j) (C₀ i j)
      (Cglobal₁ i j) hP (hCactual i j).1 (hCactual i j).2.1 (hCactual i j).2.2).2
  · intro i j
    exact (edgeFarRawCoefficients_integral v (p:K) (Lactual i j) (edgeFarLoadBlocks L i j)
      (edgeFarLoadBlocks L₁ i j) hP (hLactual i j).1 (hLactual i j).2.1 (hLactual i j).2.2).2
  · exact fun i j => (hA i j).2.2
  · exact fun i j => (hCactual i j).2.2
  · exact fun i j => (hLactual i j).2.2
  · exact fun i j => (hgactual i j).2.2
#print axioms edgeFar_rawBlockProjection_scalar_digits

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeLoadBlocks_digits {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (side : Bool) (hp : (p:K)≠0) :
    (fun a k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K))
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a,false) k :
      Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K) =
      edgeFarLoadBlocks (edgeFarNativeLeadingLoadBlock D M n p Q m side)+
        (p:K) • edgeFarLoadBlocks (edgeFarNativeFirstLoadBlock D M n p Q m side) := by
  ext a k
  change edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K))
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a,false) k =
    (if k=0 then 1 else (armHigherNativeLeadingLoad D M n p
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a) : K))+
    (p:K)*(if k=0 then 0 else armHigherNativeFirstLoad D M n p
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a))
  by_cases hk : k=0
  · simp [edgeFarLoad,hk]
  · simpa only [edgeFarLoad,Bool.false_eq_true,ite_false,hk] using
      armHigherNativeLoad_digits D M n p
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a) hp

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeRow_scalar_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 3≤p)
    (hpv : PAdicVal v p) (hP : v (p:K)=1)
    (row : ℕ × Bool) (ω : Fin p) (hω : row.1%p=ω.val) :
    let nodeR := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true
    let nodeC := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false
    let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherBorderedAmbient D M n p Q z (nodeR a) (nodeC b)
    let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (nodeC b,false)
    let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad
        (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) (nodeR a,false) k
    let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k
    let g : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialLeading D M n p row
    let g₁ : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialFirst D M n p row
    let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC (j,ω),false)
    let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarNativeFirstAugment D M n p Q z row (nodeC (j,ω),false)
    let B := fun ν : Fin p => edgeFarReferenceLeadingBlock D M n p Q m z (edgeFarNativeOrientation M n ν.val)
    let B₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K := edgeFarNativeFirstBlock D M n p Q m z
    let L : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m true
    let R : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m false
    let L₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeFirstLoadBlock D M n p Q m true
    let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeLeadingEntry D M n p Q z (nodeR a) (nodeC b)
    let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeFirstEntry D M n p Q z (nodeR a) (nodeC b)
    let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC b,false)
    let Cglobal₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarNativeFirstAugment D M n p Q z row (nodeC b,false)
    v A.det=0 →
    (∀ a b, 0≤v (A a b) ∧ (1 : WithTop ℤ)≤v ((A-A₀) a b) ∧
      (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) a b)) →
    (∀ a b, 0≤v (Cactual a b) ∧ (1 : WithTop ℤ)≤v ((Cactual-C₀) a b) ∧
      (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • Cglobal₁) a b)) →
    (∀ a k, 0≤v (Lactual a k) ∧
      (1 : WithTop ℤ)≤v ((Lactual-edgeFarLoadBlocks L) a k)) →
    (∀ a k, 0≤v (gactual a k) ∧ (1 : WithTop ℤ)≤v ((gactual-g) a k)) →
    (∀ ν i j, 0≤v (R ν i j)) →
    ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
      (((gactual-Cactual*A⁻¹*Lactual)-(g-C*(B ω)⁻¹*L ω)-
        (p:K) • (g₁-C₁*(B ω)⁻¹*L ω-
          C*((B ω)⁻¹*L₁ ω-(B ω)⁻¹*B₁ ω*(B ω)⁻¹*L ω)+
            a • (g-C*(B ω)⁻¹*L ω))) i j) := by
  dsimp only
  intro hUnit hA hC hL hg hR
  have hpp : 0<p := by omega
  have hpK : (p:K)≠0 := by intro h; simp [h] at hP
  have hA₀ := edgeFarNativeLeadingBlock_eq D M n p Q m z hEven hSupport hn hpp
  have hA₁ := edgeFarNativeFirstBlocks_eq D M n p Q m z
  have hC₀ := edgeFarNativeRowLeading_support D M n p Q m z false row ω hω
  have hC₁ := edgeFarNativeRowFirst_blocks D M n p Q m z false row ω hω
  have hLDigits := edgeFarNativeLoadBlocks_digits D M n p Q m true hpK
  have hgDigits := edgeFarNativeInitial_digits D M n p row hpK
  apply edgeFar_rawBlockProjection_scalar_digits v p hp hP ω (fun ν => edgeFarNativeOrientation M n ν.val)
    _ _ _ _ _ _ _ _ _ _ _ _ _ (edgeFarReferenceGram D M n p Q m z false)
    hUnit hR
    (fun ν => edgeFarNativeGram_orientation D M n p Q m z hEven hSupport hn hpp ν)
    (fun ν => edgeFarNativeWeight_integral v p hpv ω ν)
  · rw [← hA₀,← hA₁]
    exact hA
  · rw [← hC₀,← hC₁]
    exact hC
  · intro a k
    refine ⟨(hL a k).1,(hL a k).2,?_⟩
    rw [hLDigits]
    simp
  · intro i k
    refine ⟨(hg i k).1,(hg i k).2,?_⟩
    rw [hgDigits]
    simp
#print axioms edgeFarNativeLoadBlocks_digits
#print axioms edgeFarNativeRow_scalar_digits


private noncomputable def edgeFarNativeSideLeadingBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) (ω : Fin p) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K :=
  if side then edgeFarReferenceLeadingBlock D M n p Q m z (edgeFarNativeOrientation M n ω.val)
  else (edgeFarReferenceLeadingBlock D M n p Q m z (edgeFarNativeOrientation M n ω.val)).transpose

private noncomputable def edgeFarNativeSideFirstBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) (ω : Fin p) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K :=
  fun i j => armHigherNativeFirstEntry D M n p Q z
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side (i,ω))
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω))

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeSideLeadingBlocks_eq {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) :
    (fun a b : Fin (Q.principalPeriods+m) × Fin p => armHigherNativeLeadingEntry D M n p Q z
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a)
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side) b)) =
      Matrix.blockDiagonal (edgeFarNativeSideLeadingBlock D M n p Q m z side) := by
  have h := edgeFarNativeLeadingBlock_eq D M n p Q m z hEven hSupport hn hp
  cases side
  · have he : (fun a b : Fin (Q.principalPeriods+m) × Fin p => armHigherNativeLeadingEntry D M n p Q z
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false a)
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true b)) =
        Matrix.transpose (fun a b : Fin (Q.principalPeriods+m) × Fin p => armHigherNativeLeadingEntry D M n p Q z
          (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a)
          (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false b)) := by
      ext a b
      exact edgeFarNativeLeadingEntry_symm D M n p Q z _ _
    simp only [Bool.not_false]
    rw [he,h,Matrix.blockDiagonal_transpose]
    rfl
  · exact h

private theorem edgeFarNativeSideFirstBlocks_eq {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) :
    (fun a b : Fin (Q.principalPeriods+m) × Fin p => armHigherNativeFirstEntry D M n p Q z
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a)
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side) b)) =
      edgeFarFirstBlocks (edgeFarNativeSideFirstBlock D M n p Q m z side)
        (edgeFarNativeLeadingLoadBlock D M n p Q m side)
        (edgeFarNativeLeadingLoadBlock D M n p Q m (!side))
        (fun ω ν : Fin p => ((ν.val:K)-(ω.val:K))⁻¹) !![0,1;-1,0] := by
  funext a b
  rcases a with ⟨i,ω⟩
  rcases b with ⟨j,ν⟩
  by_cases hων : ω=ν
  · subst ν
    simp only [edgeFarFirstBlocks,ite_true,edgeFarNativeSideFirstBlock]
  · have hval : ω.val≠ν.val := by intro h; exact hων (Fin.ext h)
    simp [armHigherNativeFirstEntry,armHigherFoldResidueNode_mod,edgeFarFirstBlocks,
      hων,hval,edgeFarNativeLeadingLoadBlock,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.transpose_apply,div_eq_mul_inv]
    <;> ring

private theorem edgeFarNativeSideGram_orientation {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (ω : Fin p) :
    let U := if side then edgeFarReferenceGram D M n p Q m z false
      else (edgeFarReferenceGram D M n p Q m z false).transpose
    (edgeFarNativeLeadingLoadBlock D M n p Q m (!side) ω).transpose*
        (edgeFarNativeSideLeadingBlock D M n p Q m z side ω)⁻¹*
        edgeFarNativeLeadingLoadBlock D M n p Q m side ω =
      if edgeFarNativeOrientation M n ω.val then U.transpose else U := by
  have h := edgeFarNativeGram_orientation D M n p Q m z hEven hSupport hn hp ω
  cases side
  · have ht := congrArg Matrix.transpose h
    simpa only [Bool.not_false,edgeFarNativeSideLeadingBlock,Bool.false_eq_true,ite_false,
      Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc,apply_ite] using ht
  · exact h
#print axioms edgeFarNativeSideLeadingBlocks_eq
#print axioms edgeFarNativeSideFirstBlocks_eq
#print axioms edgeFarNativeSideGram_orientation

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeSide_scalar_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 3≤p)
    (hpv : PAdicVal v p) (hP : v (p:K)=1)
    (side : Bool) (row : ℕ × Bool) (ω : Fin p) (hω : row.1%p=ω.val) :
    let nodeR := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side
    let nodeC := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side)
    let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherBorderedAmbient D M n p Q z (nodeR a) (nodeC b)
    let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (nodeC b,false)
    let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad
        (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) (nodeR a,false) k
    let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k
    let g : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialLeading D M n p row
    let g₁ : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialFirst D M n p row
    let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC (j,ω),false)
    let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarNativeFirstAugment D M n p Q z row (nodeC (j,ω),false)
    let B := edgeFarNativeSideLeadingBlock D M n p Q m z side
    let B₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K := edgeFarNativeSideFirstBlock D M n p Q m z side
    let L : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m side
    let R : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m (!side)
    let L₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeFirstLoadBlock D M n p Q m side
    let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeLeadingEntry D M n p Q z (nodeR a) (nodeC b)
    let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeFirstEntry D M n p Q z (nodeR a) (nodeC b)
    let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC b,false)
    let Cglobal₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarNativeFirstAugment D M n p Q z row (nodeC b,false)
    v A.det=0 →
    (∀ a b, 0≤v (A a b) ∧ (1 : WithTop ℤ)≤v ((A-A₀) a b) ∧
      (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) a b)) →
    (∀ a b, 0≤v (Cactual a b) ∧ (1 : WithTop ℤ)≤v ((Cactual-C₀) a b) ∧
      (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • Cglobal₁) a b)) →
    (∀ a k, 0≤v (Lactual a k) ∧
      (1 : WithTop ℤ)≤v ((Lactual-edgeFarLoadBlocks L) a k)) →
    (∀ a k, 0≤v (gactual a k) ∧ (1 : WithTop ℤ)≤v ((gactual-g) a k)) →
    (∀ ν i j, 0≤v (R ν i j)) →
    ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
      (((gactual-Cactual*A⁻¹*Lactual)-(g-C*(B ω)⁻¹*L ω)-
        (p:K) • (g₁-C₁*(B ω)⁻¹*L ω-
          C*((B ω)⁻¹*L₁ ω-(B ω)⁻¹*B₁ ω*(B ω)⁻¹*L ω)+
            a • (g-C*(B ω)⁻¹*L ω))) i j) := by
  dsimp only
  intro hUnit hA hC hL hg hR
  have hpp : 0<p := by omega
  have hpK : (p:K)≠0 := by intro h; simp [h] at hP
  have hA₀ := edgeFarNativeSideLeadingBlocks_eq D M n p Q m z side hEven hSupport hn hpp
  have hA₁ := edgeFarNativeSideFirstBlocks_eq D M n p Q m z side
  have hC₀ := edgeFarNativeRowLeading_support D M n p Q m z (!side) row ω hω
  have hC₁ := edgeFarNativeRowFirst_blocks D M n p Q m z (!side) row ω hω
  have hLDigits := edgeFarNativeLoadBlocks_digits D M n p Q m side hpK
  have hgDigits := edgeFarNativeInitial_digits D M n p row hpK
  apply edgeFar_rawBlockProjection_scalar_digits v p hp hP ω (fun ν => edgeFarNativeOrientation M n ν.val)
    _ _ _ _ _ _ _ _ _ _ _ _ _ (if side then edgeFarReferenceGram D M n p Q m z false else (edgeFarReferenceGram D M n p Q m z false).transpose)
    hUnit hR
    (fun ν => edgeFarNativeSideGram_orientation D M n p Q m z side hEven hSupport hn hpp ν)
    (fun ν => edgeFarNativeWeight_integral v p hpv ω ν)
  · rw [← hA₀,← hA₁]
    exact hA
  · rw [← hC₀,← hC₁]
    exact hC
  · intro a k
    refine ⟨(hL a k).1,(hL a k).2,?_⟩
    rw [hLDigits]
    simp
  · intro i k
    refine ⟨(hg i k).1,(hg i k).2,?_⟩
    rw [hgDigits]
    simp
#print axioms edgeFarNativeLoadBlocks_digits
#print axioms edgeFarNativeSide_scalar_digits

private theorem edgeFarTyped_residue_interior (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (deleted : List ℕ) (T : ArmHigherResidualType) (w : ℕ)
    (hn : 0<n) (hp : 0<p)
    (hI : T.cell∈armHigherResidueCells D M u ((p:ℚ)/n))
    (ht : (w:ℤ)-armModeMoveAt M n 1∈armHigherTypeLabels M n p T)
    (hGood : ((w%p:ℕ):ℤ)∉armHigherPivotBadResidues D M n p deleted) :
    T.cell.lo<((w%p:ℕ):ℚ)/n ∧ ((w%p:ℕ):ℚ)/n<T.cell.hi := by
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp) hnQ
  obtain ⟨r,hr0,hrp,hlo,hhi,hpar,he⟩ := (armHigher_type_labels_mem M n p T _).mp ht
  have hrNat : (r.toNat:ℤ)=r := Int.toNat_of_nonneg hr0
  have hrLt : r.toNat<p := by omega
  have hwZ : (w:ℤ)=((T.period*p+r.toNat:ℕ):ℤ) := by
    push_cast
    nlinarith only [he,hrNat]
  have hw : w=T.period*p+r.toNat := by exact_mod_cast hwZ
  have hres : w%p=r.toNat := by rw [hw]; simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hrLt]
  have hrQ : ((w%p:ℕ):ℚ)=(r:ℚ) := by rw [hres]; exact_mod_cast hrNat
  have hscaledLo : (n:ℚ)*T.cell.lo≤((w%p:ℕ):ℚ) := by rwa [hrQ]
  have hscaledHi : ((w%p:ℕ):ℚ)<(n:ℚ)*T.cell.hi := by rwa [hrQ]
  have hCells : T.cell∈armHigherConsecutiveCells
      ((armHigherResidueCuts D M ((p:ℚ)/n)).foldr armHigherInsertCut [0,(p:ℚ)/n]) := by
    simpa only [armHigherResidueCells,if_neg (not_le.mpr hx)] using hI
  have hEndpoint := (armHigherConsecutiveCells_endpoints hCells).1
  have hcut : T.cell.lo∈0 :: ((p:ℚ)/n) :: armHigherResidueCuts D M ((p:ℚ)/n) := by
    rcases (armHigherFoldCuts_mem _ _ _).mp hEndpoint with h | h
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h0 | h1
      · exact List.mem_cons.mpr (Or.inl h0)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h1))))
  have hMargin := armResidueBad_margin (cuts := (0 :: ((p:ℚ)/n) ::
    armHigherResidueCuts D M ((p:ℚ)/n)).toFinset) (r := n) (p := p) (B := 4)
    (deleted := deleted.map (·+armModeMoveAt M n 1)) hGood (List.mem_toFinset.mpr hcut)
  have hMarginQ : (4:ℚ) < |((w%p:ℕ):ℚ)-(n:ℚ)*T.cell.lo| := by exact_mod_cast hMargin
  have hstrict : (n:ℚ)*T.cell.lo<((w%p:ℕ):ℚ) := by
    by_contra h
    have heq : (n:ℚ)*T.cell.lo=((w%p:ℕ):ℚ) := le_antisymm hscaledLo (le_of_not_gt h)
    rw [heq,sub_self,abs_zero] at hMarginQ
    norm_num at hMarginQ
  exact ⟨(lt_div_iff₀ hnQ).mpr (by simpa only [mul_comm] using hstrict),
    (div_lt_iff₀ hnQ).mpr (by simpa only [mul_comm] using hscaledHi)⟩
#print axioms edgeFarTyped_residue_interior


private theorem edgeFarTyped_orientation (M : TranslatedArmMode) (n p : ℕ)
    (T : ArmHigherResidualType) (w : ℕ) (hp : 0<p)
    (ht : (w:ℤ)-armModeMoveAt M n 1∈armHigherTypeLabels M n p T) :
    edgeFarNativeOrientation M n (w%p)=T.parity := by
  obtain ⟨r,hr,hw,hpar⟩ := pivotCount_native_coordinates M n p T w hp ht
  have hmod : w%p=r := by rw [hw]; simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hr]
  rw [hmod]
  have hr2 : r%2<2 := Nat.mod_lt _ (by decide)
  have hn2 : (n+armModeMoveAt M n 1)%2<2 := Nat.mod_lt _ (by decide)
  rw [show r+n+armModeMoveAt M n 1=r+(n+armModeMoveAt M n 1) by omega,Nat.add_mod] at hpar
  unfold edgeFarNativeOrientation
  cases hb : T.parity <;> simp_all <;> omega

private theorem edgeFarLocalPivot_size (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (I : ArmHigherResidueCell) (b : Bool) :
    (armHigherLocalPivot D M u x Q I b).rows.length=Q.principalPeriods+m ∧
      (armHigherLocalPivot D M u x Q I b).cols.length=Q.principalPeriods+m := by
  have h := armHigherFoldPeriods_length Q.principalPeriods m b
  simpa only [armHigherLocalPivot,armHigherPivotPeriods,hEven] using h

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarReferenceLeadingBlock_local {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m) (I : ArmHigherResidueCell) (b : Bool)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hI : I∈armHigherResidueCells D M (p%armConductor D) ((p:ℚ)/n)) :
    let P := armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q I b
    let e : Fin (Q.principalPeriods+m) ≃ Fin P.rows.length :=
      finCongr (edgeFarLocalPivot_size D M (p%armConductor D) ((p:ℚ)/n) Q m hEven I b).1.symm
    edgeFarReferenceLeadingBlock D M n p Q m z b =
      ((Polynomial.eval₂RingHom (algebraMap ℚ K) z).mapMatrix P.leading).submatrix e e := by
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  obtain ⟨hlo,hwidth,hhi⟩ := armHigherResidueCells_bounds D M (p%armConductor D) hx hI
  have hmid0 : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hmid1 : armHigherCellMid I<(p:ℚ)/n := by unfold armHigherCellMid; linarith
  dsimp only
  ext i j
  let hsize : (armHigherPivotPeriods Q b).1.length=Q.principalPeriods+m := by
    simpa only [armHigherLocalPivot] using (edgeFarLocalPivot_size D M (p%armConductor D) ((p:ℚ)/n) Q m hEven I b).1
  let e : Fin (Q.principalPeriods+m) ≃ Fin (armHigherPivotPeriods Q b).1.length := finCongr hsize.symm
  have hentry := edgeFar_PivotEntry_leading_residue D M (p%armConductor D) ((p:ℚ)/n) Q
    (edgeFarReferenceCell n p) I
    ((armHigherPivotPeriods Q b).1.getD i.val 0) ((armHigherPivotPeriods Q b).2.getD j.val 0)
    hSupport hx (edgeFarReference_mid_bounds n p hn hp).1 (edgeFarReference_mid_bounds n p hn hp).2 hmid0 hmid1
  change (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q
      (edgeFarReferenceCell n p) false ((armHigherPivotPeriods Q b).1.getD i.val 0)
      ((armHigherPivotPeriods Q b).2.getD j.val 0)).eval₂ (algebraMap ℚ K) z = _
  rw [hentry]
  congr 1
  change armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false
    ((armHigherPivotPeriods Q b).1.getD i.val 0) ((armHigherPivotPeriods Q b).2.getD j.val 0) =
    armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false
      ((armHigherPivotPeriods Q b).1.get (e i)) ((armHigherPivotPeriods Q b).2.getD (e j).val 0)
  have hei : (e i).val=i.val := rfl
  have hej : (e j).val=j.val := rfl
  have hget := List.getD_eq_get (armHigherPivotPeriods Q b).1 0 (e i)
  rw [hei] at hget
  rw [hget,hej]
#print axioms edgeFarTyped_orientation
#print axioms edgeFarLocalPivot_size
#print axioms edgeFarReferenceLeadingBlock_local
private theorem edgeFarNativeFirstLoad_congr {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p w : ℕ) (I : ArmHigherResidueCell) (hSupport : armHigherStructuredSupport D)
    (hn : 0<n) (hp : 0<p) (hP : v (p:K)=1)
    (hmid0 : 0≤armHigherCellMid I) (hmid1 : armHigherCellMid I<(p:ℚ)/n)
    (hDigits : (2 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)-
      (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) (w/p) false false : K)-
      (p:K)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) (w/p) true false : K))) :
    (1 : WithTop ℤ)≤v (armHigherNativeFirstLoad (K := K) D M n p w-
      (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) (w/p) true false : K)) := by
  unfold armHigherNativeFirstLoad
  rw [edgeFarNativeLeadingLoad_eq D M n p w (armHigherCellMid I) hSupport hn hp hmid0 hmid1]
  exact edgeFar_firstCoefficient_congr v (p:K) _ _ _ hP hDigits

private theorem edgeFarNativeFirstEntry_congr {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (w t : ℕ) (I : ArmHigherResidueCell)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (hP : v (p:K)=1)
    (hmid0 : 0≤armHigherCellMid I) (hmid1 : armHigherCellMid I<(p:ℚ)/n)
    (hres : w%p=t%p)
    (hDigits : (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false (w/p) (t/p)).eval₂ (algebraMap ℚ K) z-
      (p:K)*(armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I true (w/p) (t/p)).eval₂ (algebraMap ℚ K) z)) :
    (1 : WithTop ℤ)≤v (armHigherNativeFirstEntry D M n p Q z w t-
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I true (w/p) (t/p)).eval₂ (algebraMap ℚ K) z) := by
  simp only [armHigherNativeFirstEntry,hres,ite_true]
  rw [edgeFarNativeLeadingEntry_eq D M n p Q z w t I hSupport hn hp hres hmid0 hmid1]
  exact edgeFar_firstCoefficient_congr v (p:K) _ _ _ hP hDigits

private theorem edgeFarNodes_eq_iff_period {p w t : ℕ} (hres : w%p=t%p) :
    w=t ↔ w/p=t/p := by
  constructor
  · intro h; rw [h]
  · intro h
    calc
      w=w%p+p*(w/p) := (Nat.mod_add_div w p).symm
      _=t%p+p*(t/p) := by rw [hres,h]
      _=t := Nat.mod_add_div t p
#print axioms edgeFarNativeFirstLoad_congr
#print axioms edgeFarNativeFirstEntry_congr
#print axioms edgeFarNodes_eq_iff_period


private noncomputable def edgeFarIdealBlock {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (I : ArmHigherResidueCell) (b side first : Bool) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K :=
  fun i j => (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I first
    ((if side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2).getD i.val 0)
    ((if !side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2).getD j.val 0)).eval₂
      (algebraMap ℚ K) z

private noncomputable def edgeFarIdealLoad {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (I : ArmHigherResidueCell) (b side first : Bool) :
    Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K :=
  fun i k => if k=0 then (if first then 0 else 1) else
    (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I)
      ((if side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2).getD i.val 0)
      first false : K)

private noncomputable def edgeFarIdealInitial {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (T : ArmHigherResidualType) (first : Bool) : Matrix (Fin 1) (Fin 2) K :=
  fun _ k => if T.border then 0 else if k=0 then (if first then 0 else 1) else
    (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) T.period first false : K)

private noncomputable def edgeFarIdealBorder {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (T : ArmHigherResidualType) (side first : Bool) :
    Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
  fun _ j => (armHigherBorderDigit D M (p%armConductor D) ((p:ℚ)/n) Q T
    ((if !side then (armHigherPivotPeriods Q T.parity).1 else
      (armHigherPivotPeriods Q T.parity).2).getD j.val 0) first).eval₂ (algebraMap ℚ K) z

private theorem edgeFarNativeSideFirstBlock_congr {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (I : ArmHigherResidueCell)
    (side : Bool) (ω : Fin p) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (hP : v (p:K)=1)
    (hmid0 : 0≤armHigherCellMid I) (hmid1 : armHigherCellMid I<(p:ℚ)/n) :
    let node := fun s i => armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) s (i,ω)
    (∀ i j, (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z (node side i) (node (!side) j)-
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false
        (node side i/p) (node (!side) j/p)).eval₂ (algebraMap ℚ K) z-
      (p:K)*(armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I true
        (node side i/p) (node (!side) j/p)).eval₂ (algebraMap ℚ K) z)) →
    ∀ i j, (1 : WithTop ℤ)≤v ((edgeFarNativeSideFirstBlock D M n p Q m z side ω-
      edgeFarIdealBlock D M n p Q m z I (edgeFarNativeOrientation M n ω.val) side true) i j) := by
  dsimp only
  intro hDigits i j
  have hh := edgeFarNativeFirstEntry_congr v D M n p Q z
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side (i,ω))
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω))
    I hSupport hn hp hP hmid0 hmid1 (by simp only [armHigherFoldResidueNode_mod]) (hDigits i j)
  simpa only [Matrix.sub_apply,edgeFarNativeSideFirstBlock,edgeFarIdealBlock,
    edgeFarNativeNode_period M n p Q m hp,edgeFarNativePeriods_eq M n Q m hEven] using hh
#print axioms edgeFarNativeSideFirstBlock_congr


set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeLeadingLoadBlock_ideal {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (I : ArmHigherResidueCell) (side : Bool) (ω : Fin p) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hmid0 : 0≤armHigherCellMid I) (hmid1 : armHigherCellMid I<(p:ℚ)/n) :
    edgeFarNativeLeadingLoadBlock (K := K) D M n p Q m side ω=
      edgeFarIdealLoad D M n p Q m I (edgeFarNativeOrientation M n ω.val) side false := by
  ext i k
  by_cases hk : k=0
  · simp [edgeFarNativeLeadingLoadBlock,edgeFarIdealLoad,hk]
  · simp only [edgeFarNativeLeadingLoadBlock,edgeFarIdealLoad,hk,ite_false]
    rw [edgeFarNativeLeadingLoad_eq D M n p _ (armHigherCellMid I) hSupport hn hp hmid0 hmid1,
      edgeFarNativeNode_period M n p Q m hp side,edgeFarNativePeriods_eq M n Q m hEven ω.val side]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeFirstLoadBlock_congr {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (I : ArmHigherResidueCell)
    (side : Bool) (ω : Fin p) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (hP : v (p:K)=1)
    (hmid0 : 0≤armHigherCellMid I) (hmid1 : armHigherCellMid I<(p:ℚ)/n) :
    let node := fun i => armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) side (i,ω)
    (∀ i, (2 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false (node i) : K)-
      (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) (node i/p) false false : K)-
      (p:K)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) (node i/p) true false : K))) →
    ∀ (i : Fin (Q.principalPeriods+m)) (k : Fin 2), (1 : WithTop ℤ)≤v
      (edgeFarNativeFirstLoadBlock (K := K) D M n p Q m side ω i k-
        edgeFarIdealLoad (K := K) D M n p Q m I (edgeFarNativeOrientation M n ω.val) side true i k) := by
  dsimp only
  intro hDigits i k
  by_cases hk : k=0
  · simp [edgeFarNativeFirstLoadBlock,edgeFarIdealLoad,hk]
  · have hh := edgeFarNativeFirstLoad_congr v D M n p _ I hSupport hn hp hP hmid0 hmid1 (hDigits i)
    simpa only [Matrix.sub_apply,edgeFarNativeFirstLoadBlock,edgeFarIdealLoad,hk,ite_false,
      edgeFarNativeNode_period M n p Q m hp side,edgeFarNativePeriods_eq M n Q m hEven ω.val side] using hh

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeInitialLeading_ideal {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (T : ArmHigherResidualType)
    (row : ℕ × Bool) (hBorder : T.border=row.2) (hPeriod : row.1/p=T.period)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hmid0 : 0≤armHigherCellMid T.cell) (hmid1 : armHigherCellMid T.cell<(p:ℚ)/n) :
    edgeFarNativeInitialLeading (K := K) D M n p row=edgeFarIdealInitial D M n p T false := by
  ext i k
  cases hbr : row.2
  · by_cases hk : k=0
    · simp [edgeFarNativeInitialLeading,edgeFarIdealInitial,edgeFarLoad,hBorder,hbr,hk]
    · simp only [edgeFarNativeInitialLeading,edgeFarIdealInitial,edgeFarLoad,hBorder,hbr,
        Bool.false_eq_true,ite_false,hk]
      rw [edgeFarNativeLeadingLoad_eq D M n p _ (armHigherCellMid T.cell) hSupport hn hp hmid0 hmid1,hPeriod]
  · simp [edgeFarNativeInitialLeading,edgeFarIdealInitial,edgeFarLoad,hBorder,hbr]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeInitialFirst_congr {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (T : ArmHigherResidualType) (row : ℕ × Bool)
    (hBorder : T.border=row.2) (hPeriod : row.1/p=T.period)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (hP : v (p:K)=1)
    (hmid0 : 0≤armHigherCellMid T.cell) (hmid1 : armHigherCellMid T.cell<(p:ℚ)/n)
    (hDigits : row.2=false → (2 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*
      (armHigherNativePrefix D M n false row.1 : K)-
      (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (row.1/p) false false : K)-
      (p:K)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (row.1/p) true false : K))) :
    ∀ (i : Fin 1) (k : Fin 2), (1 : WithTop ℤ)≤v
      (edgeFarNativeInitialFirst (K := K) D M n p row i k-
        edgeFarIdealInitial (K := K) D M n p T true i k) := by
  intro i k
  cases hbr : row.2
  · by_cases hk : k=0
    · simp [edgeFarNativeInitialFirst,edgeFarIdealInitial,hBorder,hbr,hk]
    · have hh := edgeFarNativeFirstLoad_congr v D M n p row.1 T.cell hSupport hn hp hP hmid0 hmid1 (hDigits hbr)
      simpa only [Matrix.sub_apply,edgeFarNativeInitialFirst,edgeFarIdealInitial,hBorder,hbr,
        Bool.false_eq_true,ite_false,hk,hPeriod] using hh
  · simp [edgeFarNativeInitialFirst,edgeFarIdealInitial,hBorder,hbr]
#print axioms edgeFarNativeLeadingLoadBlock_ideal
#print axioms edgeFarNativeFirstLoadBlock_congr
#print axioms edgeFarNativeInitialLeading_ideal
#print axioms edgeFarNativeInitialFirst_congr

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeBorderLeading_ideal {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (side : Bool) (T : ArmHigherResidualType) (row : ℕ × Bool) (ω : Fin p)
    (hEven : Q.alternatingPeriods=2*m) (hBorder : T.border=row.2) (hPeriod : row.1/p=T.period)
    (hω : row.1%p=ω.val) (hParity : edgeFarNativeOrientation M n ω.val=T.parity)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hmid0 : 0≤armHigherCellMid T.cell) (hmid1 : armHigherCellMid T.cell<(p:ℚ)/n) :
    (fun (_ : Fin 1) j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row
      (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω),false) :
      Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K) = edgeFarIdealBorder D M n p Q m z T side false := by
  ext i j
  have hres : row.1%p=armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω)%p := by rw [hω,armHigherFoldResidueNode_mod]
  cases hbr : row.2
  · simp only [edgeFarAugment,hbr,Bool.false_eq_true,ite_false,edgeFarIdealBorder,
      armHigherBorderDigit,hBorder]
    rw [edgeFarNativeLeadingEntry_eq D M n p Q z _ _ T.cell hSupport hn hp hres hmid0 hmid1,
      hPeriod,edgeFarNativeNode_period M n p Q m hp (!side),
      edgeFarNativePeriods_eq M n Q m hEven ω.val (!side),hParity]
  · have heq : row.1=armHigherFoldResidueNode Q.principalPeriods m p
        ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω) ↔
        T.period=((if !side then (armHigherPivotPeriods Q T.parity).1 else
          (armHigherPivotPeriods Q T.parity).2).getD j.val 0) := by
      rw [edgeFarNodes_eq_iff_period hres,hPeriod,edgeFarNativeNode_period M n p Q m hp (!side),
        edgeFarNativePeriods_eq M n Q m hEven ω.val (!side),hParity]
    simp [edgeFarAugment,edgeFarIdealBorder,armHigherBorderDigit,hBorder,hbr,heq,apply_ite]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeBorderFirst_congr {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool)
    (T : ArmHigherResidualType) (row : ℕ × Bool) (ω : Fin p)
    (hEven : Q.alternatingPeriods=2*m) (hBorder : T.border=row.2) (hPeriod : row.1/p=T.period)
    (hω : row.1%p=ω.val) (hParity : edgeFarNativeOrientation M n ω.val=T.parity)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p) (hP : v (p:K)=1)
    (hmid0 : 0≤armHigherCellMid T.cell) (hmid1 : armHigherCellMid T.cell<(p:ℚ)/n) :
    let node := fun j => armHigherFoldResidueNode Q.principalPeriods m p
      ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω)
    (row.2=false → ∀ j, (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z row.1 (node j)-
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell false
        (row.1/p) (node j/p)).eval₂ (algebraMap ℚ K) z-
      (p:K)*(armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell true
        (row.1/p) (node j/p)).eval₂ (algebraMap ℚ K) z)) →
    ∀ (i : Fin 1) (j : Fin (Q.principalPeriods+m)), (1 : WithTop ℤ)≤v
      (edgeFarNativeFirstAugment D M n p Q z row (node j,false)-edgeFarIdealBorder D M n p Q m z T side true i j) := by
  dsimp only
  intro hDigits i j
  cases hbr : row.2
  · have hres : row.1%p=armHigherFoldResidueNode Q.principalPeriods m p
        ((n+armModeMoveAt M n 1)%2 == 0) (!side) (j,ω)%p := by rw [hω,armHigherFoldResidueNode_mod]
    have hh := edgeFarNativeFirstEntry_congr v D M n p Q z row.1 _ T.cell hSupport hn hp hP
      hmid0 hmid1 hres (hDigits hbr j)
    simpa only [Matrix.sub_apply,edgeFarNativeFirstAugment,edgeFarIdealBorder,armHigherBorderDigit,
      hBorder,hbr,Bool.false_or,Bool.false_eq_true,ite_false,hPeriod,
      edgeFarNativeNode_period M n p Q m hp (!side),edgeFarNativePeriods_eq M n Q m hEven ω.val (!side),hParity] using hh
  · simp [Matrix.sub_apply,edgeFarNativeFirstAugment,edgeFarIdealBorder,armHigherBorderDigit,hBorder,hbr]
#print axioms edgeFarNativeBorderLeading_ideal
#print axioms edgeFarNativeBorderFirst_congr

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeSideLeadingBlock_ideal {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (I : ArmHigherResidueCell) (side : Bool) (ω : Fin p)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hmid0 : 0≤armHigherCellMid I) (hmid1 : armHigherCellMid I<(p:ℚ)/n) :
    edgeFarNativeSideLeadingBlock D M n p Q m z side ω=
      edgeFarIdealBlock D M n p Q m z I (edgeFarNativeOrientation M n ω.val) side false := by
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  have he (i j : ℕ) := edgeFar_PivotEntry_leading_residue D M (p%armConductor D) ((p:ℚ)/n) Q
    (edgeFarReferenceCell n p) I i j hSupport hx
    (edgeFarReference_mid_bounds n p hn hp).1 (edgeFarReference_mid_bounds n p hn hp).2 hmid0 hmid1
  cases side <;> ext i j <;> simp only [edgeFarNativeSideLeadingBlock,edgeFarReferenceLeadingBlock,
    edgeFarIdealBlock,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_apply]
  · apply congrArg (fun f : Polynomial ℚ => f.eval₂ (algebraMap ℚ K) z)
    exact (he _ _).trans (armHigherFoldEntry_symm D M (p%armConductor D) ((p:ℚ)/n) Q I false _ _)
  · exact congrArg (fun f : Polynomial ℚ => f.eval₂ (algebraMap ℚ K) z) (he _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarIdealBlock_transpose {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (I : ArmHigherResidueCell) (b first : Bool) :
    edgeFarIdealBlock D M n p Q m z I b false first=
      (edgeFarIdealBlock D M n p Q m z I b true first).transpose := by
  ext i j
  simp only [edgeFarIdealBlock,Matrix.transpose_apply,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false]
  exact congrArg (fun f : Polynomial ℚ => f.eval₂ (algebraMap ℚ K) z)
    (armHigherFoldEntry_symm D M (p%armConductor D) ((p:ℚ)/n) Q I first _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarIdealBlock_local {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (I : ArmHigherResidueCell) (b first : Bool) (hEven : Q.alternatingPeriods=2*m) :
    let P := armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q I b
    let e : Fin (Q.principalPeriods+m) ≃ Fin P.rows.length :=
      finCongr (edgeFarLocalPivot_size D M (p%armConductor D) ((p:ℚ)/n) Q m hEven I b).1.symm
    edgeFarIdealBlock D M n p Q m z I b true first=
      ((Polynomial.eval₂RingHom (algebraMap ℚ K) z).mapMatrix (if first then P.first else P.leading)).submatrix e e := by
  dsimp only
  ext i j
  let hsize : (armHigherPivotPeriods Q b).1.length=Q.principalPeriods+m := by
    simpa only [armHigherLocalPivot] using (edgeFarLocalPivot_size D M (p%armConductor D) ((p:ℚ)/n) Q m hEven I b).1
  let e : Fin (Q.principalPeriods+m) ≃ Fin (armHigherPivotPeriods Q b).1.length := finCongr hsize.symm
  have hei : (e i).val=i.val := rfl
  have hej : (e j).val=j.val := rfl
  have hget := List.getD_eq_get (armHigherPivotPeriods Q b).1 0 (e i)
  rw [hei] at hget
  cases first
  · change (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false
      ((armHigherPivotPeriods Q b).1.getD i.val 0) ((armHigherPivotPeriods Q b).2.getD j.val 0)).eval₂ (algebraMap ℚ K) z =
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false
        ((armHigherPivotPeriods Q b).1.get (e i)) ((armHigherPivotPeriods Q b).2.getD (e j).val 0)).eval₂ (algebraMap ℚ K) z
    rw [hget,hej]
  · change (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I true
      ((armHigherPivotPeriods Q b).1.getD i.val 0) ((armHigherPivotPeriods Q b).2.getD j.val 0)).eval₂ (algebraMap ℚ K) z =
      (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I true
        ((armHigherPivotPeriods Q b).1.get (e i)) ((armHigherPivotPeriods Q b).2.getD (e j).val 0)).eval₂ (algebraMap ℚ K) z
    rw [hget,hej]
#print axioms edgeFarNativeSideLeadingBlock_ideal
#print axioms edgeFarIdealBlock_transpose
#print axioms edgeFarIdealBlock_local


private theorem edgeFarFirstProjection_reindex {K : Type*} [Field K]
    {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
    (A A₁ : Matrix P P K) (C C₁ : Matrix (Fin 1) P K)
    (L L₁ : Matrix P (Fin 2) K) (G : Matrix (Fin 1) (Fin 2) K) (e : R ≃ P) :
    G-C₁*A⁻¹*L-C*(A⁻¹*L₁-A⁻¹*A₁*A⁻¹*L)=
      G-C₁.submatrix id e*(A.submatrix e e)⁻¹*L.submatrix e id-
        C.submatrix id e*((A.submatrix e e)⁻¹*L₁.submatrix e id-
          (A.submatrix e e)⁻¹*A₁.submatrix e e*(A.submatrix e e)⁻¹*L.submatrix e id) := by
  simp only [Matrix.inv_submatrix_equiv,Matrix.mul_sub,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

private theorem edgeFarProjection_component {K : Type*} [Field K] {n : ℕ}
    (G : Matrix (Fin 1) (Fin 2) K) (C : Matrix (Fin 1) (Fin n) K)
    (E : Matrix (Fin n) (Fin n) K) (L : Matrix (Fin n) (Fin 2) K) (k : Fin 2) :
    (G-C*E*L) 0 k=G 0 k-(fun j => C 0 j) ⬝ᵥ (E *ᵥ fun i => L i k) := by
  simp only [Matrix.mul_assoc,Matrix.sub_apply,Matrix.mul_apply,Pi.sub_apply,Matrix.mulVec,dotProduct]

private theorem edgeFarFirstProjection_component {K : Type*} [Field K] {n : ℕ}
    (G : Matrix (Fin 1) (Fin 2) K) (C C₁ : Matrix (Fin 1) (Fin n) K)
    (E B : Matrix (Fin n) (Fin n) K) (L L₁ : Matrix (Fin n) (Fin 2) K) (k : Fin 2) :
    (G-C₁*E*L-C*(E*L₁-E*B*E*L)) 0 k=
      G 0 k-(fun j => C₁ 0 j) ⬝ᵥ (E *ᵥ fun i => L i k)-
        (fun j => C 0 j) ⬝ᵥ (E *ᵥ (fun i => L₁ i k)-E *ᵥ (B *ᵥ (E *ᵥ fun i => L i k))) := by
  simp only [Matrix.mul_assoc,Matrix.sub_apply,Matrix.mul_apply,Pi.sub_apply,Matrix.mulVec,dotProduct]
#print axioms edgeFarFirstProjection_reindex
#print axioms edgeFarProjection_component
#print axioms edgeFarFirstProjection_component

private theorem edgeFarRawLeadingBlock_data {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (A : Matrix (Fin n × ρ) (Fin n × ρ) K) (B : ρ → Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, 0≤v (A i j))
    (hDiff : ∀ i j, (1 : WithTop ℤ)≤v (A i j-Matrix.blockDiagonal B i j))
    (hUnit : v A.det=0) :
    ∀ r, v (B r).det=0 ∧ (∀ i j, 0≤v (B r i j)) ∧ (∀ i j, 0≤v ((B r)⁻¹ i j)) := by
  have hB (r : ρ) (i j : Fin n) : 0≤v (B r i j) := by
    have hh := edgeFar_integral_of_congr v (A (i,r) (j,r))
      (Matrix.blockDiagonal B (i,r) (j,r)) (hA _ _) (hDiff _ _)
    simpa only [Matrix.blockDiagonal_apply_eq] using hh
  have hu := edgeFarBlockUnits_of_congr v A B hA hDiff hUnit
  exact fun r => ⟨hu r,hB r,edgeFarInverse_integral_finite v (B r) (hB r) (hu r)⟩
#print axioms edgeFarRawLeadingBlock_data

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarIdealProjectDigits_eval {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (T : ArmHigherResidualType) (side : Bool) (hEven : Q.alternatingPeriods=2*m)
    (hd : (Polynomial.eval₂RingHom (algebraMap ℚ K) z)
      ((if side then (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity).leading else
        (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity).leading.transpose).det)≠0) :
    let B := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
    let B₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
    let C := edgeFarIdealBorder D M n p Q m z T side false
    let C₁ := edgeFarIdealBorder D M n p Q m z T side true
    let L := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
    let L₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
    let G := edgeFarIdealInitial (K := K) D M n p T false
    let G₁ := edgeFarIdealInitial (K := K) D M n p T true
    let f := Polynomial.eval₂RingHom (algebraMap ℚ K) z
    let digits := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q side T
    ∀ second : Bool,
      (f (if second then digits.leading.2 else digits.leading.1)=
        B.det^2*((G-C*B⁻¹*L) 0 (if second then 1 else 0))) ∧
      (f (if second then digits.first.2 else digits.first.1)=
        B.det^2*((G₁-C₁*B⁻¹*L-C*(B⁻¹*L₁-B⁻¹*B₁*B⁻¹*L)) 0 (if second then 1 else 0))) := by
  let P := armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity
  let f := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  let e : Fin (Q.principalPeriods+m) ≃ Fin P.rows.length :=
    finCongr (edgeFarLocalPivot_size D M (p%armConductor D) ((p:ℚ)/n) Q m hEven T.cell T.parity).1.symm
  let rows := if side then P.rows else P.cols
  let cols := if side then P.cols else P.rows
  let A := f.mapMatrix (if side then P.leading else P.leading.transpose)
  let A₁ := f.mapMatrix (if side then P.first else P.first.transpose)
  let C (first : Bool) : Matrix (Fin 1) (Fin P.rows.length) K :=
    fun _ j => f (armHigherBorderDigit D M (p%armConductor D) ((p:ℚ)/n) Q T (cols.getD j.val 0) first)
  let L (first : Bool) : Matrix (Fin P.rows.length) (Fin 2) K :=
    fun i k => if k=0 then (if first then 0 else 1) else
      (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell)
        (rows.getD i.val 0) first false : K)
  let G := edgeFarIdealInitial (K := K) D M n p T false
  let G₁ := edgeFarIdealInitial (K := K) D M n p T true
  have hBlock (first : Bool) : edgeFarIdealBlock D M n p Q m z T.cell T.parity side first=
      (f.mapMatrix (if side then (if first then P.first else P.leading)
        else (if first then P.first else P.leading).transpose)).submatrix e e := by
    cases side
    · rw [edgeFarIdealBlock_transpose,edgeFarIdealBlock_local D M n p Q m z T.cell T.parity first hEven]
      rfl
    · exact edgeFarIdealBlock_local D M n p Q m z T.cell T.parity first hEven
  have hB : edgeFarIdealBlock D M n p Q m z T.cell T.parity side false=A.submatrix e e := hBlock false
  have hB₁ : edgeFarIdealBlock D M n p Q m z T.cell T.parity side true=A₁.submatrix e e := hBlock true
  have hC (first : Bool) : edgeFarIdealBorder D M n p Q m z T side first=(C first).submatrix id e := by
    cases side <;> rfl
  have hL (first : Bool) : edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side first=
      (L first).submatrix e id := by cases side <;> rfl
  have hdet : (edgeFarIdealBlock D M n p Q m z T.cell T.parity side false).det=A.det := by
    rw [hB,Matrix.det_submatrix_equiv_self]
  dsimp only
  intro second
  rw [hdet,hB,hB₁,hC false,hC true,hL false,hL true]
  rw [← edgeFarProjection_reindex A (C false) (L false) G e e,
    ← edgeFarFirstProjection_reindex A A₁ (C false) (C true) (L false) (L true) G₁ e]
  rw [edgeFarProjection_component,edgeFarFirstProjection_component]
  have hh := edgeFar_ProjectDigits_eval D M (p%armConductor D) ((p:ℚ)/n) Q side T f hd second
  have hRat (q : ℚ) : (algebraMap ℚ K) q=(q:K) := rfl
  cases second <;>
    simpa only [G,G₁,C,L,rows,cols,A,A₁,f,P,edgeFarIdealInitial,
      Bool.false_eq_true,ite_true,ite_false,show (1 : Fin 2)≠0 by decide,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_one,Polynomial.eval₂_zero,
      Function.comp_apply,Function.comp_def,RingHom.map_det,apply_ite,map_zero,map_one,ite_self,hRat] using hh
#print axioms edgeFarIdealProjectDigits_eval

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeSide_ideal_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 3≤p)
    (hpv : PAdicVal v p) (hP : v (p:K)=1)
    (side : Bool) (row : ℕ × Bool) (ω : Fin p) (hω : row.1%p=ω.val)
    (T : ArmHigherResidualType) (hBorder : T.border=row.2) (hPeriod : row.1/p=T.period)
    (hParity : edgeFarNativeOrientation M n ω.val=T.parity)
    (hmid0 : 0≤armHigherCellMid T.cell) (hmid1 : armHigherCellMid T.cell<(p:ℚ)/n) :
    let nodeR := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side
    let nodeC := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side)
    let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherBorderedAmbient D M n p Q z (nodeR a) (nodeC b)
    let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (nodeC b,false)
    let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad
        (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) (nodeR a,false) k
    let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k
    let g : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialLeading D M n p row
    let g₁ : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialFirst D M n p row
    let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC (j,ω),false)
    let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarNativeFirstAugment D M n p Q z row (nodeC (j,ω),false)
    let B := edgeFarNativeSideLeadingBlock D M n p Q m z side
    let B₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K := edgeFarNativeSideFirstBlock D M n p Q m z side
    let L : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m side
    let R : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m (!side)
    let L₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeFirstLoadBlock D M n p Q m side
    let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeLeadingEntry D M n p Q z (nodeR a) (nodeC b)
    let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeFirstEntry D M n p Q z (nodeR a) (nodeC b)
    let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC b,false)
    let Cglobal₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarNativeFirstAugment D M n p Q z row (nodeC b,false)
    v A.det=0 →
    (∀ a b, 0≤v (A a b) ∧ (1 : WithTop ℤ)≤v ((A-A₀) a b) ∧
      (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) a b)) →
    (∀ a b, 0≤v (Cactual a b) ∧ (1 : WithTop ℤ)≤v ((Cactual-C₀) a b) ∧
      (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • Cglobal₁) a b)) →
    (∀ a k, 0≤v (Lactual a k) ∧
      (1 : WithTop ℤ)≤v ((Lactual-edgeFarLoadBlocks L) a k)) →
    (∀ a k, 0≤v (gactual a k) ∧ (1 : WithTop ℤ)≤v ((gactual-g) a k)) →
    (∀ ν i j, 0≤v (R ν i j)) →
    (∀ w, ((w=row.1 ∧ row.2=false) ∨ ∃ i, w=nodeR (i,ω)) →
      (2 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)-
        (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (w/p) false false : K)-
        (p:K)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (w/p) true false : K))) →
    (∀ w t, ((w=row.1 ∧ row.2=false) ∨ ∃ i, w=nodeR (i,ω)) → (∃ j, t=nodeC (j,ω)) →
      (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell false (w/p) (t/p)).eval₂ (algebraMap ℚ K) z-
        (p:K)*(armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell true (w/p) (t/p)).eval₂ (algebraMap ℚ K) z)) →
    let BI := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
    let BI₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
    let CI := edgeFarIdealBorder D M n p Q m z T side false
    let CI₁ := edgeFarIdealBorder D M n p Q m z T side true
    let LI := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
    let LI₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
    let GI := edgeFarIdealInitial (K := K) D M n p T false
    let GI₁ := edgeFarIdealInitial (K := K) D M n p T true
    ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
      (((gactual-Cactual*A⁻¹*Lactual)-(GI-CI*BI⁻¹*LI)-
        (p:K) • (GI₁-CI₁*BI⁻¹*LI-CI*(BI⁻¹*LI₁-BI⁻¹*BI₁*BI⁻¹*LI)+
          a • (GI-CI*BI⁻¹*LI))) i j) := by
  dsimp only
  intro hUnit hA hC hL hg hR hGoodPrefix hGoodAmbient
  let nodeR := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side
  let nodeC := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side)
  let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherBorderedAmbient D M n p Q z (nodeR a) (nodeC b)
  let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (nodeC b,false)
  let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad
        (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) (nodeR a,false) k
  let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k
  let g : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialLeading D M n p row
  let g₁ : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialFirst D M n p row
  let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC (j,ω),false)
  let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarNativeFirstAugment D M n p Q z row (nodeC (j,ω),false)
  let B := edgeFarNativeSideLeadingBlock D M n p Q m z side
  let B₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K := edgeFarNativeSideFirstBlock D M n p Q m z side
  let L : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m side
  let R : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m (!side)
  let L₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeFirstLoadBlock D M n p Q m side
  let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeLeadingEntry D M n p Q z (nodeR a) (nodeC b)
  let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeFirstEntry D M n p Q z (nodeR a) (nodeC b)
  let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC b,false)
  let Cglobal₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarNativeFirstAugment D M n p Q z row (nodeC b,false)
  let BI := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
  let BI₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
  let CI := edgeFarIdealBorder D M n p Q m z T side false
  let CI₁ := edgeFarIdealBorder D M n p Q m z T side true
  let LI := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
  let LI₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
  let GI := edgeFarIdealInitial (K := K) D M n p T false
  let GI₁ := edgeFarIdealInitial (K := K) D M n p T true
  let N₀ := g-C*(B ω)⁻¹*L ω
  let N₁ := g₁-C₁*(B ω)⁻¹*L ω-C*((B ω)⁻¹*L₁ ω-(B ω)⁻¹*B₁ ω*(B ω)⁻¹*L ω)
  let I₀ := GI-CI*BI⁻¹*LI
  let I₁ := GI₁-CI₁*BI⁻¹*LI-CI*(BI⁻¹*LI₁-BI⁻¹*BI₁*BI⁻¹*LI)
  have hpp : 0<p := by omega
  obtain ⟨a,ha,hNative⟩ := edgeFarNativeSide_scalar_digits v p D M n Q m z hEven hSupport hn hp hpv hP
    side row ω hω hUnit hA hC hL hg hR
  change ∀ i j, (2 : WithTop ℤ)≤v (((gactual-Cactual*A⁻¹*Lactual)-N₀-(p:K) • (N₁+a • N₀)) i j) at hNative
  have hBlockDiag := edgeFarNativeSideLeadingBlocks_eq D M n p Q m z side hEven hSupport hn hpp
  change A₀=Matrix.blockDiagonal B at hBlockDiag
  have hData := edgeFarRawLeadingBlock_data v A B (fun i j => (hA i j).1)
    (by intro i j; rw [← hBlockDiag]; exact (hA i j).2.1) hUnit
  have hE : ∀ i j, 0≤v ((B ω)⁻¹ i j) := (hData ω).2.2
  have hCI : ∀ i j, 0≤v (C i j) := by
    intro i j
    exact edgeFar_integral_of_congr v (Cactual i (j,ω)) (C i j) (hC i (j,ω)).1 (hC i (j,ω)).2.1
  have hLI : ∀ i j, 0≤v (L ω i j) := by
    intro i j
    exact edgeFar_integral_of_congr v (Lactual (i,ω) j) (L ω i j) (hL (i,ω) j).1 (hL (i,ω) j).2
  have hB0 : B ω=BI := by
    have hh := edgeFarNativeSideLeadingBlock_ideal D M n p Q m z T.cell side ω hSupport hn hpp hmid0 hmid1
    simpa only [hParity] using hh
  have hL0 : L ω=LI := by
    have hh := edgeFarNativeLeadingLoadBlock_ideal (K := K) D M n p Q m T.cell side ω hEven hSupport hn hpp hmid0 hmid1
    simpa only [hParity] using hh
  have hC0 : C=CI := edgeFarNativeBorderLeading_ideal D M n p Q m z side T row ω hEven hBorder hPeriod hω hParity
    hSupport hn hpp hmid0 hmid1
  have hg0 : g=GI := edgeFarNativeInitialLeading_ideal D M n p T row hBorder hPeriod hSupport hn hpp hmid0 hmid1
  have hN₀ : N₀=I₀ := by dsimp only [N₀,I₀]; rw [hg0,hC0,hB0,hL0]
  have hg1 := edgeFarNativeInitialFirst_congr v D M n p T row hBorder hPeriod hSupport hn hpp hP hmid0 hmid1
    (fun hbr => hGoodPrefix row.1 (Or.inl ⟨rfl,hbr⟩))
  have hC1 := edgeFarNativeBorderFirst_congr v D M n p Q m z side T row ω hEven hBorder hPeriod hω hParity
    hSupport hn hpp hP hmid0 hmid1
    (fun hbr j => hGoodAmbient row.1 (nodeC (j,ω)) (Or.inl ⟨rfl,hbr⟩) ⟨j,rfl⟩)
  have hB1 := edgeFarNativeSideFirstBlock_congr v D M n p Q m z T.cell side ω hEven hSupport hn hpp hP hmid0 hmid1
    (fun i j => hGoodAmbient (nodeR (i,ω)) (nodeC (j,ω)) (Or.inr ⟨i,rfl⟩) ⟨j,rfl⟩)
  have hL1 := edgeFarNativeFirstLoadBlock_congr v D M n p Q m T.cell side ω hEven hSupport hn hpp hP hmid0 hmid1
    (fun i => hGoodPrefix (nodeR (i,ω)) (Or.inr ⟨i,rfl⟩))
  simp only [hParity] at hB1 hL1
  have hPhi := edgeFar_localFirst_congr v g₁ GI₁ C C₁ CI₁ (B ω)⁻¹ (B₁ ω) BI₁ (L ω) (L₁ ω) LI₁
    hCI hE hLI hg1 hC1 hB1 hL1
  change ∀ i j, (1 : WithTop ℤ)≤v ((N₁-(GI₁-CI₁*(B ω)⁻¹*L ω-
    C*((B ω)⁻¹*LI₁-(B ω)⁻¹*BI₁*(B ω)⁻¹*L ω))) i j) at hPhi
  rw [hB0,hL0,hC0] at hPhi
  change ∀ i j, (1 : WithTop ℤ)≤v ((N₁-I₁) i j) at hPhi
  rw [hN₀] at hNative
  change ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
    (((gactual-Cactual*A⁻¹*Lactual)-I₀-(p:K) • (I₁+a • I₀)) i j)
  refine ⟨a,ha,?_⟩
  intro i j
  apply edgeFar_correctFirst v (p:K) ((gactual-Cactual*A⁻¹*Lactual) i j) (I₀ i j)
    ((N₁+a • I₀) i j) ((I₁+a • I₀) i j) hP (hNative i j)
  change (1 : WithTop ℤ)≤v (((N₁+a • I₀)-(I₁+a • I₀)) i j)
  rw [show (N₁+a • I₀)-(I₁+a • I₀)=N₁-I₁ by abel]
  exact hPhi i j
#print axioms edgeFarNativeSide_ideal_digits

private theorem edgeFarAugment_symm {K : Type*} [Field K]
    (A : ℕ → ℕ → K) (hA : ∀ w t, A w t=A t w) (row col : ℕ × Bool) :
    edgeFarAugment A row col=edgeFarAugment A col row := by
  rcases row with ⟨w,br⟩
  rcases col with ⟨t,bc⟩
  cases br <;> cases bc <;> simp [edgeFarAugment,hA,eq_comm]

private noncomputable def edgeFarNativePointProjection {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (side : Bool) (row : ℕ × Bool) : Matrix (Fin 1) (Fin 2) K :=
  let node := fun s => armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) s
  let F := fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)
  let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun a b => armHigherBorderedAmbient D M n p Q z (node side a) (node (!side) b)
  let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun _ a => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (node (!side) a,false)
  let L : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K := fun a k => edgeFarLoad F (node side a,false) k
  let G : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad F row k
  G-C*A⁻¹*L

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarProjection_selectRow {K : Type*} [Field K] {I P : Type*}
    [Fintype P] [DecidableEq P]
    (A : Matrix P P K) (C : Matrix I P K) (L : Matrix P (Fin 2) K)
    (G : Matrix I (Fin 2) K) (i : I) :
    (G-C*A⁻¹*L).submatrix (fun _ : Fin 1 => i) id=
      G.submatrix (fun _ : Fin 1 => i) id-C.submatrix (fun _ : Fin 1 => i) id*A⁻¹*L := by
  ext j k
  simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.mul_apply,id_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativePointProjection_row {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1)
    (i : Fin (armHigherBorderedLabels D M n deleted p Q true).length) :
    edgeFarNativePointProjection D M n p Q m z true
        ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false))=
      (armHigherBorderedProjectedRow D M n deleted p Q z).submatrix (fun _ : Fin 1 => i) id := by
  rw [edgeFarNativeProjectedRow_reindex D M n deleted p Q z m hEven hp hpodd,edgeFarProjection_selectRow]
  let N : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K := (armHigherBorderedPivotMatrix D M n p Q z).submatrix
    (edgeFarNativeRowIndex M n p Q m hEven hp hpodd)
    (edgeFarNativeColIndex M n p Q m hEven hp hpodd)
  have hN : N=(fun a b : Fin (Q.principalPeriods+m) × Fin p =>
      armHigherBorderedAmbient D M n p Q z
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) true a)
        (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) false b)) := by
    ext a b
    exact edgeFarNativePivot_entry D M n p Q z m hEven hp hpodd a b
  dsimp only [N] at hN
  rw [hN]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativePointProjection_col {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hp : 0<p) (hpodd : p%2=1)
    (i : Fin (armHigherBorderedLabels D M n deleted p Q true).length) :
    edgeFarNativePointProjection D M n p Q m z false
        ((armHigherBorderedLabels D M n deleted p Q false).getD i.val (0,false))=
      (armHigherBorderedProjectedCol D M n deleted p Q z).transpose.submatrix (fun _ : Fin 1 => i) id := by
  rw [edgeFarNativeProjectedCol_reindex D M n deleted p Q z m hEven hp hpodd]
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,← Matrix.mul_assoc,
    Matrix.transpose_nonsing_inv,edgeFarProjection_selectRow]
  let node := fun s => armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) s
  let row := (armHigherBorderedLabels D M n deleted p Q false).getD i.val (0,false)
  let F := fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)
  let N : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K := (armHigherBorderedPivotMatrix D M n p Q z).submatrix
    (edgeFarNativeRowIndex M n p Q m hEven hp hpodd)
    (edgeFarNativeColIndex M n p Q m hEven hp hpodd)
  let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun a b => armHigherBorderedAmbient D M n p Q z (node false a) (node true b)
  let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun _ a => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (node true a,false)
  let L : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K := fun a k => edgeFarLoad F (node false a,false) k
  let G : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad F row k
  have hN : N.transpose=A := by
    ext a b
    dsimp only [N,Matrix.transpose_apply]
    rw [edgeFarNativePivot_entry D M n p Q z m hEven hp hpodd]
    exact edgeFarNativeAmbient_symm D M n p Q z hSupport _ _
  let Braw : Matrix (Fin (Q.principalPeriods+m) × Fin p)
      (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
    fun a j => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) (node true a,false)
      ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false))
  have hC : Braw.transpose.submatrix (fun _ : Fin 1 => i) id=C := by
    ext j a
    exact edgeFarAugment_symm _ (edgeFarNativeAmbient_symm D M n p Q z hSupport) _ _
  change G-C*A⁻¹*L=G-Braw.transpose.submatrix (fun _ : Fin 1 => i) id*N.transpose⁻¹*L
  rw [hC,hN]
#print axioms edgeFarAugment_symm
#print axioms edgeFarNativePointProjection_row
#print axioms edgeFarNativePointProjection_col

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeBoundedRaw {D : TranslatedArmDesign} (M : TranslatedArmMode)
    (n p B : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (hSupport : armHigherStructuredSupport D) (he : Q.probeDegree≤1) (hCap : armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p<p^2)
    (hPrefix : ∀ (ω j : ℕ), ω<p →
      j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
      (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
        ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
          (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) ((ω:ℚ)/n) j false derivative:
            GaussField.GaussK p Unit)) ∧
      0≤GaussField.gaussVal p Unit
        ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit))) :
    let K := GaussField.GaussK p Unit
    let v := GaussField.gaussVal p Unit
    let z := betaGaussX p
    (∀ w≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p,
      0≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)) ∧
      0≤v (armHigherNativeLeadingLoad D M n p w:K) ∧
      (1 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)-
        (armHigherNativeLeadingLoad D M n p w:K))) ∧
    (∀ w≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p, ∀ t≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p,
      0≤v (armHigherBorderedAmbient D M n p Q z w t) ∧
      (1 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        armHigherNativeLeadingEntry D M n p Q z w t) ∧
      (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        armHigherNativeLeadingEntry D M n p Q z w t-
        (p:K)*armHigherNativeFirstEntry D M n p Q z w t)) := by
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let z := betaGaussX p
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : v (p:K)=1 := by rw [hpv.nat p hp.pos,Nat.Prime.multiplicity_self]; rfl
  have hNode (w : ℕ) : w/p*p+w%p=w := by simpa only [Nat.mul_comm] using Nat.div_add_mod w p
  have hSpan (w : ℕ) (hw : w≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p) :
      w/p*p+w%p≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := by
    rw [hNode]
    omega
  have hLoad (w : ℕ) (hw : w≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p) :
      0≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)) ∧
      0≤v (armHigherNativeLeadingLoad D M n p w:K) ∧
      (1 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)-
        (armHigherNativeLeadingLoad D M n p w:K)) := by
    have hh := hPrefix (w%p) (w/p) (Nat.mod_lt w hp.pos) (hSpan w hw) false
    simp only [hNode] at hh
    have hi : 0≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)) := by
      simpa only [Bool.false_eq_true,ite_false,add_zero] using hh.2
    have hc : (1 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)-
        (armHigherNativeLeadingLoad D M n p w:K)) := by
      simpa only [armHigherNativeLeadingLoad,Bool.false_eq_true,ite_false,add_zero] using hh.1
    exact ⟨hi,edgeFar_integral_of_congr v _ _ hi hc,hc⟩
  have hCross := armHigherAmbientCross_native D M n p Q B hSupport he
    (fun ω j derivative hω hj hspan => (hPrefix ω j hω hspan derivative).1)
  refine ⟨hLoad,?_⟩
  intro w hw t ht
  have hwdiv : w/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using hw.trans_lt hCap)
  have htdiv : t/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using ht.trans_lt hCap)
  have hwp : w%p<p := Nat.mod_lt w hp.pos
  have htp : t%p<p := Nat.mod_lt t hp.pos
  have hSame : w%p=t%p → (1 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
      armHigherNativeLeadingEntry D M n p Q z w t) := by
    intro hres
    have htEq : t/p*p+w%p=t := by rw [hres,hNode]
    have hh := hCross.1 (w%p) (w/p) (t/p) hwp hwdiv htdiv
      (hSpan w hw) (by rw [htEq]; omega)
    rw [hNode,htEq] at hh
    simpa only [armHigherNativeLeadingEntry,hres,ite_true,Polynomial.coe_eval₂RingHom,z,v] using hh
  have hOff : w%p≠t%p → (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
      (p:K)*((armHigherNativeLeadingLoad D M n p t:K)-(armHigherNativeLeadingLoad D M n p w:K))/((t:K)-(w:K))) := by
    intro hres
    have hh := hCross.2 (w%p) (t%p) (w/p) (t/p) hwp htp hres
      hwdiv htdiv (hSpan w hw) (hSpan t ht)
    simp only [hNode] at hh
    exact hh
  have hDigits := armHigherNativeEntry_digits v D M n p Q z w t hpv hP
    (hLoad w hw).2.1 (hLoad t ht).2.1 hOff
  have hFirst := armHigherNativeFirstEntry_integral v D M n p Q z w t hpv hP
    (hLoad w hw).2.1 (hLoad t ht).2.1 hSame
  have hLeading : (1 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
      armHigherNativeLeadingEntry D M n p Q z w t) := by
    rw [show armHigherBorderedAmbient D M n p Q z w t-armHigherNativeLeadingEntry D M n p Q z w t=
      (armHigherBorderedAmbient D M n p Q z w t-armHigherNativeLeadingEntry D M n p Q z w t-
        (p:K)*armHigherNativeFirstEntry D M n p Q z w t)+
        (p:K)*armHigherNativeFirstEntry D M n p Q z w t by ring]
    apply (le_min ((by norm_num : (1 : WithTop ℤ)≤2).trans hDigits) ?_).trans (v.map_add _ _)
    rw [AddValuation.map_mul,hP]
    simpa only [add_zero] using add_le_add (le_refl (1 : WithTop ℤ)) hFirst
  have hInt : 0≤v (armHigherBorderedAmbient D M n p Q z w t) := by
    apply armHigherAmbient_integral_of_native_prefix v D M n p Q z w t hSupport hp hpv hP
      (translatedLownerGaussProbe_beta p).1 ?_ ?_
    · apply Int.ofNat_lt.mp
      rcases le_total (w:ℤ) t with hle | hle
      · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hle)]
        have hh := ht.trans_lt hCap
        omega
      · rw [Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr hle)]
        have hh := hw.trans_lt hCap
        omega
    · intro r hr d
      have hrCap : r≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> assumption
      have hh := (hPrefix (r%p) (r/p) (Nat.mod_lt r hp.pos) (hSpan r hrCap) d).2
      rwa [hNode] at hh
  exact ⟨hInt,hLeading,hDigits⟩
#print axioms edgeFarNativeBoundedRaw

private theorem edgeFarExactFirst_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P x a b : K) (hP : v P=1)
    (hExact : x=a+P*b) (hLeading : (1 : WithTop ℤ)≤v (x-a)) : 0≤v b := by
  have hp : P≠0 := by intro h; simp [h] at hP
  have he : b=(x-a)/P := by rw [hExact]; field_simp [hp]; ring
  rw [he]
  exact edgeFar_firstCoefficient_integral v P x a hP hLeading

private theorem edgeFarExactFirst_matrix_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {I J : Type*} (P : K)
    (A A₀ A₁ : Matrix I J K) (hP : v P=1) (hExact : A=A₀+P • A₁)
    (hLeading : ∀ i j, (1 : WithTop ℤ)≤v ((A-A₀) i j)) : ∀ i j, 0≤v (A₁ i j) := by
  intro i j
  apply edgeFarExactFirst_integral v P (A i j) (A₀ i j) (A₁ i j) hP
  · have hh := congrArg (fun A : Matrix I J K => A i j) hExact
    exact hh
  · exact hLeading i j

private theorem edgeFarLocalProjection_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {n : ℕ}
    (G G₁ : Matrix (Fin 1) (Fin 2) K) (C C₁ : Matrix (Fin 1) (Fin n) K)
    (E B₁ : Matrix (Fin n) (Fin n) K) (L L₁ : Matrix (Fin n) (Fin 2) K)
    (hg : ∀ i j, 0≤v (G i j)) (hg1 : ∀ i j, 0≤v (G₁ i j))
    (hc : ∀ i j, 0≤v (C i j)) (hc1 : ∀ i j, 0≤v (C₁ i j))
    (he : ∀ i j, 0≤v (E i j)) (hb1 : ∀ i j, 0≤v (B₁ i j))
    (hl : ∀ i j, 0≤v (L i j)) (hl1 : ∀ i j, 0≤v (L₁ i j)) :
    (∀ i j, 0≤v ((G-C*E*L) i j)) ∧
    (∀ i j, 0≤v ((G₁-C₁*E*L-C*(E*L₁-E*B₁*E*L)) i j)) := by
  have hce := edgeFar_matrix_mul_bound v 0 C E hc he
  have hcel := edgeFar_matrix_mul_bound v 0 (C*E) L hce hl
  have hc1el := edgeFar_matrix_mul_bound v 0 (C₁*E) L
    (edgeFar_matrix_mul_bound v 0 C₁ E hc1 he) hl
  have hel1 := edgeFar_matrix_mul_bound v 0 E L₁ he hl1
  have hebe := edgeFar_matrix_mul_bound v 0 (E*B₁) E
    (edgeFar_matrix_mul_bound v 0 E B₁ he hb1) he
  have hebel := edgeFar_matrix_mul_bound v 0 (E*B₁*E) L hebe hl
  have hinner : ∀ i j, 0≤v ((E*L₁-E*B₁*E*L) i j) := fun i j => v.map_le_sub (hel1 i j) (hebel i j)
  have hlast := edgeFar_matrix_mul_bound v 0 C (E*L₁-E*B₁*E*L) hc hinner
  exact ⟨fun i j => v.map_le_sub (hg i j) (hcel i j),
    fun i j => v.map_le_sub (v.map_le_sub (hg1 i j) (hc1el i j)) (hlast i j)⟩
#print axioms edgeFarExactFirst_matrix_integral
#print axioms edgeFarLocalProjection_integral

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeSide_ideal_transport {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) [Fact p.Prime]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (hEven : Q.alternatingPeriods=2*m)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 3≤p)
    (hpv : PAdicVal v p) (hP : v (p:K)=1)
    (side : Bool) (row : ℕ × Bool) (ω : Fin p) (hω : row.1%p=ω.val)
    (T : ArmHigherResidualType) (hBorder : T.border=row.2) (hPeriod : row.1/p=T.period)
    (hParity : edgeFarNativeOrientation M n ω.val=T.parity)
    (hmid0 : 0≤armHigherCellMid T.cell) (hmid1 : armHigherCellMid T.cell<(p:ℚ)/n) :
    let nodeR := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side
    let nodeC := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side)
    let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherBorderedAmbient D M n p Q z (nodeR a) (nodeC b)
    let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (nodeC b,false)
    let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad
        (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) (nodeR a,false) k
    let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k
    let g : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialLeading D M n p row
    let g₁ : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialFirst D M n p row
    let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC (j,ω),false)
    let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarNativeFirstAugment D M n p Q z row (nodeC (j,ω),false)
    let B := edgeFarNativeSideLeadingBlock D M n p Q m z side
    let B₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K := edgeFarNativeSideFirstBlock D M n p Q m z side
    let L : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m side
    let R : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m (!side)
    let L₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeFirstLoadBlock D M n p Q m side
    let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeLeadingEntry D M n p Q z (nodeR a) (nodeC b)
    let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeFirstEntry D M n p Q z (nodeR a) (nodeC b)
    let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC b,false)
    let Cglobal₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarNativeFirstAugment D M n p Q z row (nodeC b,false)
    v A.det=0 →
    (∀ a b, 0≤v (A a b) ∧ (1 : WithTop ℤ)≤v ((A-A₀) a b) ∧
      (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) a b)) →
    (∀ a b, 0≤v (Cactual a b) ∧ (1 : WithTop ℤ)≤v ((Cactual-C₀) a b) ∧
      (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • Cglobal₁) a b)) →
    (∀ a k, 0≤v (Lactual a k) ∧
      (1 : WithTop ℤ)≤v ((Lactual-edgeFarLoadBlocks L) a k)) →
    (∀ a k, 0≤v (gactual a k) ∧ (1 : WithTop ℤ)≤v ((gactual-g) a k)) →
    (∀ ν i j, 0≤v (R ν i j)) →
    (∀ w, ((w=row.1 ∧ row.2=false) ∨ ∃ i, w=nodeR (i,ω)) →
      (2 : WithTop ℤ)≤v ((p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)-
        (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (w/p) false false : K)-
        (p:K)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (w/p) true false : K))) →
    (∀ w t, ((w=row.1 ∧ row.2=false) ∨ ∃ i, w=nodeR (i,ω)) → (∃ j, t=nodeC (j,ω)) →
      (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell false (w/p) (t/p)).eval₂ (algebraMap ℚ K) z-
        (p:K)*(armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell true (w/p) (t/p)).eval₂ (algebraMap ℚ K) z)) →
    let BI := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
    let BI₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
    let CI := edgeFarIdealBorder D M n p Q m z T side false
    let CI₁ := edgeFarIdealBorder D M n p Q m z T side true
    let LI := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
    let LI₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
    let GI := edgeFarIdealInitial (K := K) D M n p T false
    let GI₁ := edgeFarIdealInitial (K := K) D M n p T true
    v BI.det=0 ∧ (∀ i j, 0≤v ((GI-CI*BI⁻¹*LI) i j)) ∧
    (∀ i j, 0≤v ((GI₁-CI₁*BI⁻¹*LI-CI*(BI⁻¹*LI₁-BI⁻¹*BI₁*BI⁻¹*LI)) i j)) ∧
    ∃ a : K, 0≤v a ∧ ∀ i j, (2 : WithTop ℤ)≤v
      (((gactual-Cactual*A⁻¹*Lactual)-(GI-CI*BI⁻¹*LI)-
        (p:K) • (GI₁-CI₁*BI⁻¹*LI-CI*(BI⁻¹*LI₁-BI⁻¹*BI₁*BI⁻¹*LI)+
          a • (GI-CI*BI⁻¹*LI))) i j) := by
  dsimp only
  intro hUnit hA hC hL hg hR hGoodPrefix hGoodAmbient
  let nodeR := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side
  let nodeC := armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side)
  let A : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherBorderedAmbient D M n p Q z (nodeR a) (nodeC b)
  let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (nodeC b,false)
  let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
      fun a k => edgeFarLoad
        (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) (nodeR a,false) k
  let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k => edgeFarLoad
      (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w : K)) row k
  let g : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialLeading D M n p row
  let g₁ : Matrix (Fin 1) (Fin 2) K := edgeFarNativeInitialFirst D M n p row
  let C : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC (j,ω),false)
  let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m)) K :=
      fun _ j => edgeFarNativeFirstAugment D M n p Q z row (nodeC (j,ω),false)
  let B := edgeFarNativeSideLeadingBlock D M n p Q m z side
  let B₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin (Q.principalPeriods+m)) K := edgeFarNativeSideFirstBlock D M n p Q m z side
  let L : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m side
  let R : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeLeadingLoadBlock D M n p Q m (!side)
  let L₁ : Fin p → Matrix (Fin (Q.principalPeriods+m)) (Fin 2) K := edgeFarNativeFirstLoadBlock D M n p Q m side
  let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeLeadingEntry D M n p Q z (nodeR a) (nodeC b)
  let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun a b => armHigherNativeFirstEntry D M n p Q z (nodeR a) (nodeC b)
  let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (nodeC b,false)
  let Cglobal₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
      fun _ b => edgeFarNativeFirstAugment D M n p Q z row (nodeC b,false)
  let BI := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
  let BI₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
  let CI := edgeFarIdealBorder D M n p Q m z T side false
  let CI₁ := edgeFarIdealBorder D M n p Q m z T side true
  let LI := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
  let LI₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
  let GI := edgeFarIdealInitial (K := K) D M n p T false
  let GI₁ := edgeFarIdealInitial (K := K) D M n p T true
  let N₀ := g-C*(B ω)⁻¹*L ω
  let N₁ := g₁-C₁*(B ω)⁻¹*L ω-C*((B ω)⁻¹*L₁ ω-(B ω)⁻¹*B₁ ω*(B ω)⁻¹*L ω)
  let I₀ := GI-CI*BI⁻¹*LI
  let I₁ := GI₁-CI₁*BI⁻¹*LI-CI*(BI⁻¹*LI₁-BI⁻¹*BI₁*BI⁻¹*LI)
  have hpp : 0<p := by omega
  have hpK : (p:K)≠0 := by intro h; simp [h] at hP
  have hDigits := edgeFarNativeSide_ideal_digits v p D M n Q m z hEven hSupport hn hp hpv hP side row ω hω
    T hBorder hPeriod hParity hmid0 hmid1 hUnit hA hC hL hg hR hGoodPrefix hGoodAmbient
  have hBlockDiag := edgeFarNativeSideLeadingBlocks_eq D M n p Q m z side hEven hSupport hn hpp
  change A₀=Matrix.blockDiagonal B at hBlockDiag
  have hData := edgeFarRawLeadingBlock_data v A B (fun i j => (hA i j).1)
    (by intro i j; rw [← hBlockDiag]; exact (hA i j).2.1) hUnit
  have hE : ∀ i j, 0≤v ((B ω)⁻¹ i j) := (hData ω).2.2
  have hCI : ∀ i j, 0≤v (C i j) := by
    intro i j
    exact edgeFar_integral_of_congr v (Cactual i (j,ω)) (C i j) (hC i (j,ω)).1 (hC i (j,ω)).2.1
  have hLI : ∀ i j, 0≤v (L ω i j) := by
    intro i j
    exact edgeFar_integral_of_congr v (Lactual (i,ω) j) (L ω i j) (hL (i,ω) j).1 (hL (i,ω) j).2
  have hB0 : B ω=BI := by
    have hh := edgeFarNativeSideLeadingBlock_ideal D M n p Q m z T.cell side ω hSupport hn hpp hmid0 hmid1
    simpa only [hParity] using hh
  have hL0 : L ω=LI := by
    have hh := edgeFarNativeLeadingLoadBlock_ideal (K := K) D M n p Q m T.cell side ω hEven hSupport hn hpp hmid0 hmid1
    simpa only [hParity] using hh
  have hC0 : C=CI := edgeFarNativeBorderLeading_ideal D M n p Q m z side T row ω hEven hBorder hPeriod hω hParity
    hSupport hn hpp hmid0 hmid1
  have hg0 : g=GI := edgeFarNativeInitialLeading_ideal D M n p T row hBorder hPeriod hSupport hn hpp hmid0 hmid1
  have hg1 := edgeFarNativeInitialFirst_congr v D M n p T row hBorder hPeriod hSupport hn hpp hP hmid0 hmid1
    (fun hbr => hGoodPrefix row.1 (Or.inl ⟨rfl,hbr⟩))
  have hC1 := edgeFarNativeBorderFirst_congr v D M n p Q m z side T row ω hEven hBorder hPeriod hω hParity
    hSupport hn hpp hP hmid0 hmid1
    (fun hbr j => hGoodAmbient row.1 (nodeC (j,ω)) (Or.inl ⟨rfl,hbr⟩) ⟨j,rfl⟩)
  have hB1 := edgeFarNativeSideFirstBlock_congr v D M n p Q m z T.cell side ω hEven hSupport hn hpp hP hmid0 hmid1
    (fun i j => hGoodAmbient (nodeR (i,ω)) (nodeC (j,ω)) (Or.inr ⟨i,rfl⟩) ⟨j,rfl⟩)
  have hL1 := edgeFarNativeFirstLoadBlock_congr v D M n p Q m T.cell side ω hEven hSupport hn hpp hP hmid0 hmid1
    (fun i => hGoodPrefix (nodeR (i,ω)) (Or.inr ⟨i,rfl⟩))
  simp only [hParity] at hB1 hL1
  have hgNative : ∀ i j, 0≤v (g i j) := fun i j =>
    edgeFar_integral_of_congr v (gactual i j) (g i j) (hg i j).1 (hg i j).2
  have hB1Native : ∀ i j, 0≤v (B₁ ω i j) := by
    intro i j
    exact (edgeFarRawCoefficients_integral v (p:K) (A (i,ω) (j,ω))
      (A₀ (i,ω) (j,ω)) (A₁ (i,ω) (j,ω)) hP (hA _ _).1 (hA _ _).2.1 (hA _ _).2.2).2
  have hC1Native : ∀ i j, 0≤v (C₁ i j) := by
    intro i j
    exact (edgeFarRawCoefficients_integral v (p:K) (Cactual i (j,ω))
      (C₀ i (j,ω)) (Cglobal₁ i (j,ω)) hP (hC i (j,ω)).1 (hC i (j,ω)).2.1 (hC i (j,ω)).2.2).2
  have hLExact := edgeFarNativeLoadBlocks_digits D M n p Q m side hpK
  change Lactual=edgeFarLoadBlocks L+(p:K) • edgeFarLoadBlocks L₁ at hLExact
  have hL1Native := edgeFarExactFirst_matrix_integral v (p:K) Lactual (edgeFarLoadBlocks L)
    (edgeFarLoadBlocks L₁) hP hLExact (fun i j => (hL i j).2)
  have hgExact := edgeFarNativeInitial_digits D M n p row hpK
  change gactual=g+(p:K) • g₁ at hgExact
  have hg1Native := edgeFarExactFirst_matrix_integral v (p:K) gactual g g₁ hP hgExact (fun i j => (hg i j).2)
  have hBI1 : ∀ i j, 0≤v (BI₁ i j) := fun i j =>
    edgeFar_integral_of_congr v (B₁ ω i j) (BI₁ i j) (hB1Native i j) (hB1 i j)
  have hCI1 : ∀ i j, 0≤v (CI₁ i j) := fun i j =>
    edgeFar_integral_of_congr v (C₁ i j) (CI₁ i j) (hC1Native i j) (hC1 i j)
  have hLI1 : ∀ i j, 0≤v (LI₁ i j) := fun i j =>
    edgeFar_integral_of_congr v (L₁ ω i j) (LI₁ i j) (hL1Native (i,ω) j) (hL1 i j)
  have hGI1 : ∀ i j, 0≤v (GI₁ i j) := fun i j =>
    edgeFar_integral_of_congr v (g₁ i j) (GI₁ i j) (hg1Native i j) (hg1 i j)
  have hGI : ∀ i j, 0≤v (GI i j) := by rw [← hg0]; exact hgNative
  have hCIdeal : ∀ i j, 0≤v (CI i j) := by rw [← hC0]; exact hCI
  have hLIdeal : ∀ i j, 0≤v (LI i j) := by rw [← hL0]; exact hLI
  have hEIdeal : ∀ i j, 0≤v (BI⁻¹ i j) := by rw [← hB0]; exact hE
  have hBIUnit : v BI.det=0 := by rw [← hB0]; exact (hData ω).1
  have hI := edgeFarLocalProjection_integral v GI GI₁ CI CI₁ BI⁻¹ BI₁ LI LI₁
    hGI hGI1 hCIdeal hCI1 hEIdeal hBI1 hLIdeal hLI1
  exact ⟨hBIUnit,hI.1,hI.2,hDigits⟩
#print axioms edgeFarNativeSide_ideal_transport

private theorem edgeFarIdealBlock_det {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (I : ArmHigherResidueCell) (b side : Bool) (hEven : Q.alternatingPeriods=2*m) :
    (edgeFarIdealBlock D M n p Q m z I b side false).det=
      (Polynomial.eval₂RingHom (algebraMap ℚ K) z) (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q I b) := by
  cases side
  · rw [edgeFarIdealBlock_transpose,Matrix.det_transpose,
      edgeFarIdealBlock_local D M n p Q m z I b false hEven,Matrix.det_submatrix_equiv_self]
    simp only [Bool.false_eq_true,ite_false]
    rw [← RingHom.map_det]
    rfl
  · rw [edgeFarIdealBlock_local D M n p Q m z I b false hEven,Matrix.det_submatrix_equiv_self]
    simp only [Bool.false_eq_true,ite_false]
    rw [← RingHom.map_det]
    rfl

private theorem edgeFarClear_scalar_digits {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P d x u₀ u₁ a : K) (hd : v d=0)
    (hError : (2 : WithTop ℤ)≤v (x-u₀-P*(u₁+a*u₀))) :
    (2 : WithTop ℤ)≤v (d^2*x-d^2*u₀-P*(d^2*u₁+a*(d^2*u₀))) := by
  rw [show d^2*x-d^2*u₀-P*(d^2*u₁+a*(d^2*u₀))=d^2*(x-u₀-P*(u₁+a*u₀)) by ring,
    AddValuation.map_mul,AddValuation.map_pow,hd]
  simpa using hError

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarIdealNumerator_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (z : K)
    (T : ArmHigherResidualType) (side : Bool) (hEven : Q.alternatingPeriods=2*m)
    (U : Matrix (Fin 1) (Fin 2) K) (a : K)
    (hUnit : v (edgeFarIdealBlock D M n p Q m z T.cell T.parity side false).det=0) :
    let B := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
    let B₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
    let C := edgeFarIdealBorder D M n p Q m z T side false
    let C₁ := edgeFarIdealBorder D M n p Q m z T side true
    let L := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
    let L₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
    let G := edgeFarIdealInitial (K := K) D M n p T false
    let G₁ := edgeFarIdealInitial (K := K) D M n p T true
    let T₀ := G-C*B⁻¹*L
    let T₁ := G₁-C₁*B⁻¹*L-C*(B⁻¹*L₁-B⁻¹*B₁*B⁻¹*L)
    let f := Polynomial.eval₂RingHom (algebraMap ℚ K) z
    let digits := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q side T
    let d := f (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity)
    (∀ i j, 0≤v (T₀ i j)) → (∀ i j, 0≤v (T₁ i j)) →
    (∀ i j, (2 : WithTop ℤ)≤v ((U-T₀-(p:K) • (T₁+a • T₀)) i j)) →
    v d=0 ∧ ∀ second : Bool,
      0≤v (f (if second then digits.leading.2 else digits.leading.1)) ∧
      0≤v (f (if second then digits.first.2 else digits.first.1)) ∧
      (2 : WithTop ℤ)≤v (d^2*U 0 (if second then 1 else 0)-
        f (if second then digits.leading.2 else digits.leading.1)-
        (p:K)*(f (if second then digits.first.2 else digits.first.1)+
          a*f (if second then digits.leading.2 else digits.leading.1))) := by
  dsimp only
  intro hT₀ hT₁ hError
  let B := edgeFarIdealBlock D M n p Q m z T.cell T.parity side false
  let B₁ := edgeFarIdealBlock D M n p Q m z T.cell T.parity side true
  let C := edgeFarIdealBorder D M n p Q m z T side false
  let C₁ := edgeFarIdealBorder D M n p Q m z T side true
  let L := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side false
  let L₁ := edgeFarIdealLoad (K := K) D M n p Q m T.cell T.parity side true
  let G := edgeFarIdealInitial (K := K) D M n p T false
  let G₁ := edgeFarIdealInitial (K := K) D M n p T true
  let T₀ := G-C*B⁻¹*L
  let T₁ := G₁-C₁*B⁻¹*L-C*(B⁻¹*L₁-B⁻¹*B₁*B⁻¹*L)
  let f := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  let digits := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q side T
  have hDet := edgeFarIdealBlock_det D M n p Q m z T.cell T.parity side hEven
  have hdEq : f ((if side then (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity).leading else
      (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity).leading.transpose).det)=B.det := by
    cases side <;> simpa only [Bool.false_eq_true,ite_true,ite_false,Matrix.det_transpose,armHigherPivotDet] using hDet.symm
  have hd : f ((if side then (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity).leading else
      (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity).leading.transpose).det)≠0 := by
    rw [hdEq]
    exact (edgeFarUnit_of_value_zero v B.det hUnit).ne_zero
  have hEval := edgeFarIdealProjectDigits_eval D M n p Q m z T side hEven hd
  refine ⟨?_,?_⟩
  · rw [← hDet]
    exact hUnit
  · intro second
    let k : Fin 2 := if second then 1 else 0
    have hEval₀ : f (if second then digits.leading.2 else digits.leading.1)=B.det^2*(T₀ 0 k) := (hEval second).1
    have hEval₁ : f (if second then digits.first.2 else digits.first.1)=B.det^2*(T₁ 0 k) := (hEval second).2
    have hInt (x : K) (hx : 0≤v x) : 0≤v (B.det^2*x) := by
      rw [AddValuation.map_mul,AddValuation.map_pow,hUnit]
      simpa using hx
    refine ⟨?_,?_,?_⟩
    · rw [hEval₀]
      exact hInt _ (hT₀ 0 k)
    · rw [hEval₁]
      exact hInt _ (hT₁ 0 k)
    · have hh := edgeFarClear_scalar_digits v (p:K) B.det (U 0 k) (T₀ 0 k) (T₁ 0 k) a hUnit (hError 0 k)
      rw [← hEval₀,← hEval₁,hDet] at hh
      exact hh
#print axioms edgeFarIdealBlock_det
#print axioms edgeFarIdealNumerator_digits

private noncomputable def edgeFarNativePointPivot {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (z : K) (side : Bool) :
    Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
  fun a b => armHigherBorderedAmbient D M n p Q z
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a)
    (armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) (!side) b)

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativePointPivot_unit {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (z : K) (side : Bool)
    (hEven : Q.alternatingPeriods=2*m) (hSupport : armHigherStructuredSupport D)
    (hp : 0<p) (hpodd : p%2=1)
    (hUnit : v (armHigherBorderedPivotMatrix D M n p Q z).det=0) :
    v (edgeFarNativePointPivot D M n p Q m z side).det=0 := by
  have hTrue : v (edgeFarNativePointPivot D M n p Q m z true).det=0 := by
    let N := armHigherBorderedPivotMatrix D M n p Q z
    let er := edgeFarNativeRowIndex M n p Q m hEven hp hpodd
    let ec := edgeFarNativeColIndex M n p Q m hEven hp hpodd
    have heq : N.submatrix er ec=edgeFarNativePointPivot D M n p Q m z true := by
      ext a b
      exact edgeFarNativePivot_entry D M n p Q z m hEven hp hpodd a b
    rw [← heq]
    exact (det_reindex_val (v := v) N er ec).trans hUnit
  cases side
  · have ht : edgeFarNativePointPivot D M n p Q m z false=
        (edgeFarNativePointPivot D M n p Q m z true).transpose := by
      ext a b
      exact edgeFarNativeAmbient_symm D M n p Q z hSupport _ _
    rw [ht,Matrix.det_transpose]
    exact hTrue
  · exact hTrue

private theorem edgeFarNativeNode_window (M : TranslatedArmMode) (n p B : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hQ : Q.principalPeriods+Q.alternatingPeriods≤B) (side : Bool)
    (a : Fin (Q.principalPeriods+m) × Fin p) :
    armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side a≤
      armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := by
  have hperiod := armHigherFoldResidueNode_period_lt Q.principalPeriods m p
    ((n+armModeMoveAt M n 1)%2 == 0) side hp a
  have hQ' : Q.principalPeriods+2*m≤B := by rwa [hEven] at hQ
  have hlt := (Nat.div_lt_iff_lt_mul hp).mp (hperiod.trans_le hQ')
  omega

private theorem edgeFarResidual_window (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p B : ℕ) (deleted : List ℕ) (Q : ArmHigherPivotShape) (hp : 0<p)
    (hQ : Q.principalPeriods+Q.alternatingPeriods≤B) (side : Bool) (row : ℕ × Bool)
    (hrow : row∈armHigherBorderedLabels D M n deleted p Q side) :
    row.1≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := by
  rcases row with ⟨w,br⟩
  cases br
  · have hh : w∈armHigherNativePhysicalLabels D M n deleted side ∧
        w∉armHigherBorderedPivotLabels M n p Q side := by
      simpa [armHigherBorderedLabels,translatedLownerResidual] using hrow
    have hp := (armHigherNativePhysicalLabels_mem D M n deleted side w).mp hh.1
    have hwt : (w:ℤ)-armModeMoveAt M n 1<(n:ℤ)+2*armModeSuffixAt M n := by
      rcases (armHigher_physical_side_mem M n deleted side _).mp hp with hc | hs
      · have hm := Int.natCast_nonneg (armModeSuffixAt M n)
        omega
      · exact hs.2.1
    dsimp only [Prod.fst]
    omega
  · have hh : w∈armHigherBorderedPivotLabels M n p Q (!side) ∧
        w∉armHigherNativePhysicalLabels D M n deleted (!side) := by
      simpa [armHigherBorderedLabels,translatedLownerResidual] using hrow
    have hlt := pivotCount_pivot_label_lt Q p ((n+armModeMoveAt M n 1)%2 == 0) (!side) w hh.1
    have hle := hlt.trans_le (Nat.mul_le_mul_right p hQ)
    dsimp only [Prod.fst]
    omega
#print axioms edgeFarNativePointPivot_unit
#print axioms edgeFarNativeNode_window
#print axioms edgeFarResidual_window


private def edgeFarLeadingPrefixSource (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p B : ℕ)
    [Fact p.Prime] : Prop :=
  ∀ (ω j : ℕ), ω<p → j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
    (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
      ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
        (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
        (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) ((ω:ℚ)/n) j false derivative:GaussField.GaussK p Unit)) ∧
    0≤GaussField.gaussVal p Unit ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
      (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit))

private def edgeFarGoodPrefixSource (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p B : ℕ)
    [Fact p.Prime] (deleted : List ℕ) : Prop :=
  ∀ (I : ArmHigherResidueCell) (ω j : ℕ), I∈armHigherResidueCells D M (p%armConductor D) ((p:ℚ)/n) →
    ω<p → (ω:ℤ)∉armHigherPivotBadResidues D M n p deleted → I.lo<(ω:ℚ)/n → (ω:ℚ)/n<I.hi →
    j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
    (2 : WithTop ℤ)≤GaussField.gaussVal p Unit
      ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
        (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
        (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) j false derivative:GaussField.GaussK p Unit)-
        (p:GaussField.GaussK p Unit)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n)
          (armHigherCellMid I) j true derivative:GaussField.GaussK p Unit))

set_option backward.isDefEq.respectTransparency false in
private theorem edgeFarNativeTypedPoint_digits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p B : ℕ) [Fact p.Prime] (deleted : List ℕ) (Q : ArmHigherPivotShape) (m : ℕ)
    (side : Bool) (row : ℕ × Bool)
    (a : Fin (if side then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1 else
      (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2).length)
    (ha : armHigherBorderedTypeIndex D M n deleted p Q side row=some a)
    (hrow : row∈armHigherBorderedLabels D M n deleted p Q side)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp3 : 3≤p) (hpodd : p%2=1)
    (he : Q.probeDegree≤1) (hEven : Q.alternatingPeriods=2*m)
    (hQ : Q.principalPeriods+Q.alternatingPeriods≤B)
    (hCap : armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p<p^2)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0)
    (hLeading : edgeFarLeadingPrefixSource D M n p B)
    (hGood : edgeFarGoodPrefixSource D M n p B deleted) :
    let K := GaussField.GaussK p Unit
    let v := GaussField.gaussVal p Unit
    let f := Polynomial.eval₂RingHom (algebraMap ℚ K) (betaGaussX p)
    let T := (if side then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1 else
      (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2).get a
    let digits := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q side T
    let d := f (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q T.cell T.parity)
    ∃ correction : K, 0≤v correction ∧ v d=0 ∧ ∀ second : Bool,
      0≤v (f (if second then digits.leading.2 else digits.leading.1)) ∧
      0≤v (f (if second then digits.first.2 else digits.first.1)) ∧
      (2 : WithTop ℤ)≤v (d^2*(edgeFarNativePointProjection D M n p Q m (betaGaussX p) side row) 0
        (if second then 1 else 0)-f (if second then digits.leading.2 else digits.leading.1)-
        (p:K)*(f (if second then digits.first.2 else digits.first.1)+
          correction*f (if second then digits.leading.2 else digits.leading.1))) := by
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let z := betaGaussX p
  let ts := if side then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1 else
    (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2
  let T := ts.get a
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : v (p:K)=1 := by rw [hpv.nat p hp.pos,Nat.Prime.multiplicity_self]; rfl
  have hpK : (p:K)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let ω : Fin p := ⟨row.1%p,Nat.mod_lt row.1 hp.pos⟩
  have hType := (armHigherPivotTypeIndex_iff D M n deleted p Q side row a hn hp.pos).mp ha
  have hBorder : T.border=row.2 := hType.2.1
  have ht : (row.1:ℤ)-armModeMoveAt M n 1∈armHigherTypeLabels M n p T := hType.2.2
  have hGoodResidue : (ω.val:ℤ)∉armHigherPivotBadResidues D M n p deleted := hType.1
  have hI := (armHigher_pivot_type_occupancy D M (p%armConductor D) ((p:ℚ)/n) Q side T (List.get_mem ts a)).1
  have hPeriod := armHigherBorderedType_period D M n deleted p Q side row a ha hp.pos
  have hParity : edgeFarNativeOrientation M n ω.val=T.parity := edgeFarTyped_orientation M n p T row.1 hp.pos ht
  have hInterior := edgeFarTyped_residue_interior D M n p (p%armConductor D) deleted T row.1 hn hp.pos hI ht hGoodResidue
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  obtain ⟨hlo,hwidth,hhi⟩ := armHigherResidueCells_bounds D M (p%armConductor D) hx hI
  have hmid0 : 0≤armHigherCellMid T.cell := by unfold armHigherCellMid; linarith
  have hmid1 : armHigherCellMid T.cell<(p:ℚ)/n := by unfold armHigherCellMid; linarith
  let cap := armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p
  let node := fun s => armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) s
  have hNode (s : Bool) (i : Fin (Q.principalPeriods+m) × Fin p) : node s i≤cap :=
    edgeFarNativeNode_window M n p B Q m hEven hp.pos hQ s i
  have hRow : row.1≤cap := edgeFarResidual_window D M n p B deleted Q hp.pos hQ side row hrow
  have hRaw := edgeFarNativeBoundedRaw M n p B Q hSupport he hCap hLeading
  let A := edgeFarNativePointPivot D M n p Q m z side
  let A₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun i j => armHigherNativeLeadingEntry D M n p Q z (node side i) (node (!side) j)
  let A₁ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun i j => armHigherNativeFirstEntry D M n p Q z (node side i) (node (!side) j)
  let Cactual : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun _ j => edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (node (!side) j,false)
  let C₀ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun _ j => edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (node (!side) j,false)
  let C₁ : Matrix (Fin 1) (Fin (Q.principalPeriods+m) × Fin p) K :=
    fun _ j => edgeFarNativeFirstAugment D M n p Q z row (node (!side) j,false)
  let Lactual : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K := fun i k =>
    edgeFarLoad (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)) (node side i,false) k
  let gactual : Matrix (Fin 1) (Fin 2) K := fun _ k =>
    edgeFarLoad (fun w => (p:K)^armHigherOrder D*(armHigherNativePrefix D M n false w:K)) row k
  have hA : ∀ i j, 0≤v (A i j) ∧ (1 : WithTop ℤ)≤v ((A-A₀) i j) ∧
      (2 : WithTop ℤ)≤v ((A-A₀-(p:K) • A₁) i j) := fun i j => hRaw.2 _ (hNode side i) _ (hNode (!side) j)
  have hC : ∀ i j, 0≤v (Cactual i j) ∧ (1 : WithTop ℤ)≤v ((Cactual-C₀) i j) ∧
      (2 : WithTop ℤ)≤v ((Cactual-C₀-(p:K) • C₁) i j) := by
    intro i j
    have hh := hRaw.2 row.1 hRow (node (!side) j) (hNode (!side) j)
    refine ⟨?_,?_,edgeFarNativeAugment_digits v D M n p Q z row (node (!side) j,false) hh.2.2⟩
    · change 0≤v (edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (node (!side) j,false))
      cases hbr : row.2
      · simpa only [edgeFarAugment,hbr,Bool.false_eq_true,ite_false] using hh.1
      · simp only [edgeFarAugment,hbr,ite_true,Bool.false_eq_true,ite_false]
        split_ifs <;> simp
    · change (1 : WithTop ℤ)≤v (edgeFarAugment (armHigherBorderedAmbient D M n p Q z) row (node (!side) j,false)-
        edgeFarAugment (armHigherNativeLeadingEntry D M n p Q z) row (node (!side) j,false))
      cases hbr : row.2
      · simpa only [edgeFarAugment,hbr,Bool.false_eq_true,ite_false] using hh.2.1
      · simp [edgeFarAugment,hbr]
  let L₀ : Matrix (Fin (Q.principalPeriods+m) × Fin p) (Fin 2) K :=
    edgeFarLoadBlocks (edgeFarNativeLeadingLoadBlock D M n p Q m side)
  have hL : ∀ i k, 0≤v (Lactual i k) ∧ (1 : WithTop ℤ)≤v ((Lactual-L₀) i k) := by
    intro i k
    have hh := hRaw.1 (node side i) (hNode side i)
    by_cases hk : k=0
    · simp [Lactual,L₀,edgeFarLoad,edgeFarLoadBlocks,edgeFarNativeLeadingLoadBlock,hk]
    · simpa only [Lactual,L₀,Matrix.sub_apply,edgeFarLoad,edgeFarLoadBlocks,edgeFarNativeLeadingLoadBlock,
        hk,Bool.false_eq_true,ite_false] using And.intro hh.1 hh.2.2
  let g₀ := edgeFarNativeInitialLeading (K := K) D M n p row
  have hg : ∀ i k, 0≤v (gactual i k) ∧ (1 : WithTop ℤ)≤v ((gactual-g₀) i k) := by
    intro i k
    have hh := hRaw.1 row.1 hRow
    cases hbr : row.2
    · by_cases hk : k=0
      · simp [gactual,g₀,edgeFarNativeInitialLeading,edgeFarLoad,hbr,hk]
      · simpa only [gactual,g₀,Matrix.sub_apply,edgeFarNativeInitialLeading,edgeFarLoad,
          hbr,hk,Bool.false_eq_true,ite_false] using And.intro hh.1 hh.2.2
    · simp [gactual,g₀,edgeFarNativeInitialLeading,edgeFarLoad,hbr]
  have hR : ∀ ν i k, 0≤v (edgeFarNativeLeadingLoadBlock (K := K) D M n p Q m (!side) ν i k) := by
    intro ν i k
    have hh := (hRaw.1 (node (!side) (i,ν)) (hNode (!side) (i,ν))).2.1
    by_cases hk : k=0
    · simp [edgeFarNativeLeadingLoadBlock,hk]
    · simpa only [edgeFarNativeLeadingLoadBlock,hk,ite_false] using hh
  have hDecomp (w : ℕ) (hw : w%p=ω.val) : w/p*p+ω.val=w := by
    rw [← hw]
    simpa only [Nat.mul_comm] using Nat.div_add_mod w p
  have hGoodPoint (w : ℕ) (hw : w≤cap) (hm : w%p=ω.val) (d : Bool) :
      (2 : WithTop ℤ)≤v ((p:K)^(armHigherOrder D+if d then 1 else 0)*(armHigherNativePrefix D M n d w:K)-
        (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (w/p) false d:K)-
        (p:K)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid T.cell) (w/p) true d:K)) := by
    have hh := hGood T.cell ω.val (w/p) hI ω.isLt hGoodResidue hInterior.1 hInterior.2
      (by rw [hDecomp w hm]; exact hw) d
    rwa [hDecomp w hm] at hh
  have hSet (w : ℕ) (hw : ((w=row.1 ∧ row.2=false) ∨ ∃ i, w=node side (i,ω))) : w≤cap ∧ w%p=ω.val := by
    rcases hw with ⟨rfl,hbr⟩ | ⟨i,rfl⟩
    · exact ⟨hRow,rfl⟩
    · exact ⟨hNode side (i,ω),armHigherFoldResidueNode_mod ..⟩
  have hGoodAmbient (w t : ℕ) (hw : w≤cap) (ht : t≤cap) (hmw : w%p=ω.val) (hmt : t%p=ω.val) :
      (2 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell false (w/p) (t/p)).eval₂ (algebraMap ℚ K) z-
        (p:K)*(armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q T.cell true (w/p) (t/p)).eval₂ (algebraMap ℚ K) z) := by
    have hwdiv : w/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using hw.trans_lt hCap)
    have htdiv : t/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_two] using ht.trans_lt hCap)
    have hh := armHigherNativeAmbient_digits_of_prefix v D M n p (p%armConductor D) ((p:ℚ)/n) Q T.cell z
      ω.val (w/p) (t/p) hSupport he hpK
      (fun hne => ambient_node_unit v hpv (w/p) (t/p) (by
        simpa only [Nat.mod_eq_of_lt hwdiv,Nat.mod_eq_of_lt htdiv] using hne))
      (by
        intro r hr d
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · simpa only [hDecomp w hmw] using hGoodPoint w hw hmw d
        · simpa only [hDecomp t hmt] using hGoodPoint t ht hmt d)
    simpa only [hDecomp w hmw,hDecomp t hmt] using hh
  have hModelUnit := edgeFarNativePointPivot_unit v D M n p Q m z side hEven hSupport hp.pos hpodd hUnit
  obtain ⟨hBIUnit,hInt₀,hInt₁,correction,hCorrection,hProjected⟩ :=
    edgeFarNativeSide_ideal_transport v p D M n Q m z hEven hSupport hn hp3 hpv hP side row ω rfl
      T hBorder hPeriod hParity hmid0 hmid1 hModelUnit hA hC hL hg hR
      (fun w hw => by
        obtain ⟨hwb,hwm⟩ := hSet w hw
        simpa only [Bool.false_eq_true,ite_false,add_zero] using hGoodPoint w hwb hwm false)
      (fun w t hw ht => by
        obtain ⟨hwb,hwm⟩ := hSet w hw
        obtain ⟨j,rfl⟩ := ht
        exact hGoodAmbient w (node (!side) (j,ω)) hwb (hNode (!side) (j,ω)) hwm (armHigherFoldResidueNode_mod ..))
  have hNumerator := edgeFarIdealNumerator_digits v D M n p Q m z T side hEven
    (edgeFarNativePointProjection D M n p Q m z side row) correction hBIUnit hInt₀ hInt₁ hProjected
  exact ⟨correction,hCorrection,hNumerator.1,hNumerator.2⟩
#print axioms edgeFarNativeTypedPoint_digits
set_option backward.isDefEq.respectTransparency false in
/-- Native P6(a): the literal far numerator packet, from the analytic
leading and GOOD two-digit prefix producers and the actual pivot unit. -/
theorem armHigherProjectedTransport_point (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p B : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (a : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.length)
    (b : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.length)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (ha : armHigherBorderedRowType D M n deleted p Q i=some a)
    (hb : armHigherBorderedColType D M n deleted p Q j=some b)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp3 : 3≤p) (hpodd : p%2=1)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m) (he : Q.probeDegree≤1)
    (hQ : Q.principalPeriods+Q.alternatingPeriods≤B)
    (hCap : armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p<p^2)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0)
    (hLeading :
      ∀ (ω j : ℕ), ω<p → j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
        (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
          ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
            (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
            (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) ((ω:ℚ)/n) j false derivative:GaussField.GaussK p Unit)) ∧
        0≤GaussField.gaussVal p Unit ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)))
    (hGood :
      ∀ (I : ArmHigherResidueCell) (ω j : ℕ), I∈armHigherResidueCells D M (p%armConductor D) ((p:ℚ)/n) →
        ω<p → (ω:ℤ)∉armHigherPivotBadResidues D M n p deleted → I.lo<(ω:ℚ)/n → (ω:ℚ)/n<I.hi →
        j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
        (2 : WithTop ℤ)≤GaussField.gaussVal p Unit
          ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
            (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
            (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) j false derivative:GaussField.GaussK p Unit)-
            (p:GaussField.GaussK p Unit)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n)
              (armHigherCellMid I) j true derivative:GaussField.GaussK p Unit))) :
    let K := GaussField.GaussK p Unit
    let v := GaussField.gaussVal p Unit
    let z := betaGaussX p
    let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
    let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
    let A : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length)
      (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K := armHigherBorderedMatrix D M n deleted p Q z
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
    let dr := ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q R.cell R.parity)
    let dc := ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q C.cell C.parity)
    let vr := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q true R
    let vc := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q false C
    let wedge (x y : Polynomial ℚ × Polynomial ℚ) := x.1*y.2-x.2*y.1
    let leading := ev (wedge vr.leading vc.leading)
    let first := ev (wedge vr.leading vc.first+wedge vr.first vc.leading)
    v dr=0 ∧ v dc=0 ∧ 0≤v leading ∧ 0≤v first ∧
      ∃ alpha beta : K, 0≤v alpha ∧ 0≤v beta ∧
        (2 : WithTop ℤ)≤v (dr^2*dc^2*((((wc:ℤ)-(wr:ℤ)):ℤ):K)*A i j/(p:K)-
          alpha*leading-(p:K)*(alpha*first+beta*leading)) := by
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let z := betaGaussX p
  let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
  let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
  let A : Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length)
      (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K := armHigherBorderedMatrix D M n deleted p Q z
  let row : ℕ × Bool := (armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)
  let col : ℕ × Bool := (armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)
  let wr := row.1
  let wc := col.1
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  let dr := ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q R.cell R.parity)
  let dc := ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q C.cell C.parity)
  let vr := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q true R
  let vc := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q false C
  let wedge (x y : Polynomial ℚ × Polynomial ℚ) := x.1*y.2-x.2*y.1
  let leading := ev (wedge vr.leading vc.leading)
  let first := ev (wedge vr.leading vc.first+wedge vr.first vc.leading)
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : v (p:K)=1 := by rw [hpv.nat p hp.pos,Nat.Prime.multiplicity_self]; rfl
  have hpK : (p:K)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hPivotSquare := edgeFarNative_square M n p Q m hEven hp.pos hpodd
  have hResidualSquare := armHigherBorderedLabels_length D M n deleted p Q hPivotSquare
  have hRowMem : row∈armHigherBorderedLabels D M n deleted p Q true :=
    armHigherBordered_getD_mem _ rfl i
  have hColMem : col∈armHigherBorderedLabels D M n deleted p Q false :=
    armHigherBordered_getD_mem _ hResidualSquare j
  obtain ⟨ar,har,hdr,hRows⟩ := edgeFarNativeTypedPoint_digits D M n p B deleted Q m true row a ha hRowMem
    hSupport hn hp3 hpodd he hEven hQ hCap hUnit hLeading hGood
  obtain ⟨ac,hac,hdc,hCols⟩ := edgeFarNativeTypedPoint_digits D M n p B deleted Q m false col b hb hColMem
    hSupport hn hp3 hpodd he hEven hQ hCap hUnit hLeading hGood
  have hActualRow := edgeFarNativePointProjection_row D M n deleted p Q m z hEven hp.pos hpodd i
  change edgeFarNativePointProjection D M n p Q m z true row=_ at hActualRow
  rw [hActualRow] at hRows
  simp only [Matrix.submatrix_apply,id_eq] at hRows
  have hActualCol := edgeFarNativePointProjection_col D M n deleted p Q m z hEven hSupport hp.pos hpodd j
  change edgeFarNativePointProjection D M n p Q m z false col=_ at hActualCol
  rw [hActualCol] at hCols
  simp only [Matrix.submatrix_apply,Matrix.transpose_apply,id_eq] at hCols
  have hR₀ := hRows false
  have hR₁ := hRows true
  have hC₀ := hCols false
  have hC₁ := hCols true
  simp only [Bool.false_eq_true,ite_true,ite_false] at hR₀ hR₁ hC₀ hC₁
  let u : K × K := (dr^2*armHigherBorderedProjectedRow D M n deleted p Q z i 0,
    dr^2*armHigherBorderedProjectedRow D M n deleted p Q z i 1)
  let w : K × K := (dc^2*armHigherBorderedProjectedCol D M n deleted p Q z 0 j,
    dc^2*armHigherBorderedProjectedCol D M n deleted p Q z 1 j)
  let u₀ : K × K := (ev vr.leading.1,ev vr.leading.2)
  let u₁ : K × K := (ev vr.first.1,ev vr.first.2)
  let w₀ : K × K := (ev vc.leading.1,ev vc.leading.2)
  let w₁ : K × K := (ev vc.first.1,ev vc.first.2)
  have hu₀ : 0≤v u₀.1 ∧ 0≤v u₀.2 := ⟨hR₀.1,hR₁.1⟩
  have hu₁ : 0≤v u₁.1 ∧ 0≤v u₁.2 := ⟨hR₀.2.1,hR₁.2.1⟩
  have hw₀ : 0≤v w₀.1 ∧ 0≤v w₀.2 := ⟨hC₀.1,hC₁.1⟩
  have hw₁ : 0≤v w₁.1 ∧ 0≤v w₁.2 := ⟨hC₀.2.1,hC₁.2.1⟩
  have hU : (2 : WithTop ℤ)≤v (u.1-u₀.1-(p:K)*(u₁.1+ar*u₀.1)) ∧
      (2 : WithTop ℤ)≤v (u.2-u₀.2-(p:K)*(u₁.2+ar*u₀.2)) := ⟨hR₀.2.2,hR₁.2.2⟩
  have hW : (2 : WithTop ℤ)≤v (w.1-w₀.1-(p:K)*(w₁.1+ac*w₀.1)) ∧
      (2 : WithTop ℤ)≤v (w.2-w₀.2-(p:K)*(w₁.2+ac*w₀.2)) := ⟨hC₀.2.2,hC₁.2.2⟩
  have hWedge := edgeFar_wedge_scalarCorrection v (p:K) u w u₀ u₁ w₀ w₁ ar ac hP hu₀ hu₁ hw₀ hw₁ har hac hU hW
  have hD := armHigherBordered_displacement D M n deleted p Q z hSupport
    (edgeFarUnit_of_value_zero v _ hUnit) i j
  change ((wc:K)-(wr:K))*A i j=(p:K)*
    (armHigherBorderedProjectedRow D M n deleted p Q z i 0*armHigherBorderedProjectedCol D M n deleted p Q z 1 j-
      armHigherBorderedProjectedRow D M n deleted p Q z i 1*armHigherBorderedProjectedCol D M n deleted p Q z 0 j) at hD
  have hActual : u.1*w.2-u.2*w.1=dr^2*dc^2*((((wc:ℤ)-(wr:ℤ)):ℤ):K)*A i j/(p:K) := by
    apply (eq_div_iff hpK).mpr
    simp only [Int.cast_sub,Int.cast_natCast]
    rw [mul_assoc (dr^2*dc^2),hD]
    dsimp only [u,w]
    ring
  have hLead : leading=u₀.1*w₀.2-u₀.2*w₀.1 := by
    simp only [leading,wedge,u₀,w₀,map_sub,map_mul]
  have hFirst : first=(u₀.1*w₁.2-u₀.2*w₁.1)+(u₁.1*w₀.2-u₁.2*w₀.1) := by
    simp only [first,wedge,u₀,u₁,w₀,w₁,map_add,map_sub,map_mul]
  rw [hActual,← hLead,← hFirst] at hWedge
  have hMul (x y : K) (hx : 0≤v x) (hy : 0≤v y) : 0≤v (x*y) := by
    rw [AddValuation.map_mul]
    exact add_nonneg hx hy
  have hWedgeInt (x y : K × K) (hx : 0≤v x.1 ∧ 0≤v x.2) (hy : 0≤v y.1 ∧ 0≤v y.2) :
      0≤v (x.1*y.2-x.2*y.1) := v.map_le_sub (hMul _ _ hx.1 hy.2) (hMul _ _ hx.2 hy.1)
  have hLeadingInt : 0≤v leading := by rw [hLead]; exact hWedgeInt u₀ w₀ hu₀ hw₀
  have hFirstInt : 0≤v first := by
    rw [hFirst]
    exact (le_min (hWedgeInt u₀ w₁ hu₀ hw₁) (hWedgeInt u₁ w₀ hu₁ hw₀)).trans (v.map_add _ _)
  exact ⟨hdr,hdc,hLeadingInt,hFirstInt,1,ar+ac,by simp,
    (le_min har hac).trans (v.map_add _ _),by simpa only [one_mul] using hWedge⟩
#print axioms armHigherProjectedTransport_point
end CatalanCore.Uniform.Content.Generic.UR
