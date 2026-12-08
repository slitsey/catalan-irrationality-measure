module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerBase

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- One unit of extraction at each of the selected rows or columns. -/
def lownerLevelWeight {h : ℕ} (s : Finset (Fin h)) (i : Fin h) : ℤ :=
  if i ∈ s then 1 else 0

noncomputable def lownerLevelScale {h : ℕ} (P : K) (s : Finset (Fin h)) :
    Matrix (Fin h) (Fin h) K :=
  Matrix.diagonal fun i => if i ∈ s then P⁻¹ else 1

private theorem lownerLevelScale_val {P : K} (hp : v P = 1) {h : ℕ}
    (s : Finset (Fin h)) :
    v (lownerLevelScale P s).det = ((-(s.card : ℤ)) : WithTop ℤ) := by
  rw [lownerLevelScale, Matrix.det_diagonal]
  have hprod : (∏ i : Fin h, if i ∈ s then P⁻¹ else 1) = ∏ _ ∈ s, P⁻¹ := by
    rw [← Finset.prod_filter]
    simp
  rw [hprod, Finset.prod_const, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, v_zpow v hp]
  simp

/-- Extract one power of the uniformizer from each selected row and column. -/
noncomputable def lownerLevelExtract {h : ℕ} (P : K) (A : Matrix (Fin h) (Fin h) K)
    (rows cols : Finset (Fin h)) : Matrix (Fin h) (Fin h) K :=
  lownerLevelScale P rows * A * lownerLevelScale P cols

theorem lownerLevelExtract_apply {h : ℕ} (P : K) (A : Matrix (Fin h) (Fin h) K)
    (rows cols : Finset (Fin h)) (i j : Fin h) :
    lownerLevelExtract P A rows cols i j =
      (if i ∈ rows then P⁻¹ else 1) * A i j * (if j ∈ cols then P⁻¹ else 1) := by
  simp [lownerLevelExtract, lownerLevelScale, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem lownerLevelExtract_integral {P : K} (hp : v P = 1) {h : ℕ}
    (H : Matrix (Fin h) (Fin h) K)
    (rows cols : Finset (Fin h))
    (hdiv : ∀ i j, ((lownerLevelWeight rows i + lownerLevelWeight cols j : ℤ) : WithTop ℤ) ≤
      v (H i j)) :
    ∀ i j, 0 ≤ v (lownerLevelExtract P H rows cols i j) := by
  let D := lownerLevelScale P rows
  let E := lownerLevelScale P cols
  have hv (s : Finset (Fin h)) (i : Fin h) :
      v (if i ∈ s then P⁻¹ else 1) = ((-lownerLevelWeight s i : ℤ) : WithTop ℤ) := by
    by_cases hi : i ∈ s
    · simp only [hi, if_true, lownerLevelWeight]
      rw [← zpow_neg_one, v_zpow v hp]
    · simp [hi, lownerLevelWeight]
  intro i j
  change 0 ≤ v ((D * H * E) i j)
  have he : (D * H * E) i j =
      ((if i ∈ rows then P⁻¹ else 1) * H i j) * (if j ∈ cols then P⁻¹ else 1) := by
    simp [D, E, lownerLevelScale, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [he, AddValuation.map_mul, AddValuation.map_mul, hv, hv]
  let a := lownerLevelWeight rows i
  let b := lownerLevelWeight cols j
  change 0 ≤ ((-a : ℤ) : WithTop ℤ) + v (H i j) + ((-b : ℤ) : WithTop ℤ)
  have hh := add_le_add (add_le_add (le_refl ((-a : ℤ) : WithTop ℤ)) (hdiv i j))
    (le_refl ((-b : ℤ) : WithTop ℤ))
  have hzero : ((-a : ℤ) : WithTop ℤ) + ((a + b : ℤ) : WithTop ℤ) +
      ((-b : ℤ) : WithTop ℤ) = 0 := by
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    norm_num
  rwa [hzero] at hh

/-- The extracted rows and columns contribute their cardinalities, in
addition to the remaining determinant contribution. -/
theorem lownerLevelRectangle_gain {P : K} (hp : v P = 1) {h : ℕ}
    (A L Q : Matrix (Fin h) (Fin h) K) (hL : v L.det = 0) (hQ : v Q.det = 0)
    (rows cols : Finset (Fin h)) (gain : ℕ)
    (hdet : (gain : WithTop ℤ) ≤ v (lownerLevelExtract P (L * A * Q) rows cols).det) :
    ((rows.card + cols.card + gain : ℕ) : WithTop ℤ) ≤ v A.det := by
  unfold lownerLevelExtract at hdet
  simp only [Matrix.det_mul, AddValuation.map_mul, hL, hQ, lownerLevelScale_val v hp,
    zero_add, add_zero] at hdet
  let e : ℤ := ((rows.card + cols.card : ℕ) : ℤ)
  let r : ℤ := -(rows.card : ℤ)
  let c : ℤ := -(cols.card : ℤ)
  have hsum : ((-e : ℤ) : WithTop ℤ) = (r : WithTop ℤ) + (c : WithTop ℤ) := by
    rw [← WithTop.coe_add]
    congr 1
    simp [e, r, c, add_comm]
  have h0 : (gain : WithTop ℤ) ≤ ((-e : ℤ) : WithTop ℤ) + v A.det := by
    rw [hsum]
    change (gain : WithTop ℤ) ≤ (r : WithTop ℤ) + v A.det + (c : WithTop ℤ) at hdet
    simpa only [add_assoc, add_left_comm, add_comm] using hdet
  have hcancel : (e : WithTop ℤ) + ((-e : ℤ) : WithTop ℤ) = 0 := by
    rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
  have h1 := add_le_add (le_refl (e : WithTop ℤ)) h0
  rw [← add_assoc, hcancel, zero_add] at h1
  rw [show (gain : WithTop ℤ) = ((gain : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add] at h1
  simpa [e] using h1

/-- A certified level rectangle contributes every selected row and column.
The corner must have two units of divisibility, as in Paper II §4.3. -/
theorem lownerLevelRectangle_det {P : K} (hp : v P = 1) {h : ℕ}
    (A L Q : Matrix (Fin h) (Fin h) K) (hL : v L.det = 0) (hQ : v Q.det = 0)
    (rows cols : Finset (Fin h))
    (hdiv : ∀ i j, ((lownerLevelWeight rows i + lownerLevelWeight cols j : ℤ) : WithTop ℤ) ≤
      v ((L * A * Q) i j)) :
    (((rows.card : ℤ) + (cols.card : ℤ) : ℤ) : WithTop ℤ) ≤ v A.det := by
  have h := lownerLevelRectangle_gain v hp A L Q hL hQ rows cols 0
    (by simpa using v_det_nonneg (v := v) _ (lownerLevelExtract_integral v hp _ rows cols hdiv))
  exact_mod_cast h

end

end CatalanCore.Uniform.Content.Generic.UR
