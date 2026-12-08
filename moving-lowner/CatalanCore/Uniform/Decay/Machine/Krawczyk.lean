module

public import CatalanCore.Uniform.Decay.Class.CurveSignKrawczyk
public import CatalanCore.Uniform.Decay.Machine.Curve

@[expose] public section

/-!# DF03 Part A: Krawczyk certificates generated from boxes

The root supplies only `CertifiedParameters.boxes`. Everything else in a `KrawczykCert` is
generated here: centre and radius from the box, the left inverse as the midpoint Jacobian, the
preconditioner as its exact rational inverse (fraction-free-style Gauss-Jordan; any matrix is sound
because `krawczykCheck` verifies the inverse identity), residual and Jacobian from a proved
`EnclosureEvaluator`, and the contraction as the largest computed row bound.

Soundness reduces to the built `krawczykCheck_sound`; nothing of Krawczyk's theorem is reproved.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign

/-! ## Boxes -/

/-- Midpoint of a rational interval. -/
def ratMid (I : RatInterval) : ℚ := (I.lo + I.hi) / 2

/-- Half-width of a rational interval. -/
def ratHalfWidth (I : RatInterval) : ℚ := (I.hi - I.lo) / 2

/-- The closed box of reals inside the given intervals. -/
def boxCarrier {n : ℕ} (boxes : Fin n → RatInterval) : Set (Fin n → ℝ) :=
  {x | ∀ i, (boxes i).Contains (x i)}

/-! ## The enclosure evaluator -/

/-- A proved evaluator for a map `F` with derivative `D`: computable enclosures of `F` at the box
midpoint and of the Jacobian over the box, each with its soundness field. `Valid boxes` records when
the evaluator's certification (for the curve: the box is the root's own and every row evaluator
reported `ok`) holds; soundness is claimed only there. -/
structure EnclosureEvaluator (n : ℕ) where
  F : (Fin n → ℝ) → (Fin n → ℝ)
  D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  Valid : (Fin n → RatInterval) → Prop
  residualAt : (Fin n → RatInterval) → Fin n → RatInterval
  jacobianOver : (Fin n → RatInterval) → Fin n → Fin n → RatInterval
  /-- `residualAt boxes` encloses `F` at the midpoint of the boxes (when the midpoint is in them). -/
  residual_sound : ∀ boxes, Valid boxes →
    (fun j ↦ ((ratMid (boxes j) : ℚ) : ℝ)) ∈ boxCarrier boxes →
    ∀ i, (residualAt boxes i).Contains (F (fun j ↦ ((ratMid (boxes j) : ℚ) : ℝ)) i)
  jacobian_sound : ∀ boxes, Valid boxes → ∀ x ∈ boxCarrier boxes,
    ∀ i j, (jacobianOver boxes i j).Contains (D x (Pi.single j 1) i)

/-! ## Generation -/

/-- Swap rows `k` and `p`. -/
def swapRows (rows : List (List ℚ)) (k p : ℕ) : List (List ℚ) :=
  rows.mapIdx fun i r ↦ if i = k then rows.getD p [] else if i = p then rows.getD k [] else r

/-- One Gauss-Jordan step on the augmented rows: pivot on column `k` (first nonzero entry at row
`≥ k`; if none, the rows are left alone, so the final matrix is not an inverse and the check fails). -/
def gaussJordanStep (rows : List (List ℚ)) (k : ℕ) : List (List ℚ) :=
  match (List.range rows.length).find? (fun r ↦ k ≤ r && decide ((rows.getD r []).getD k 0 ≠ 0)) with
  | none => rows
  | some p =>
    let swapped := swapRows rows k p
    let pivotRow := (swapped.getD k []).map fun x ↦ x / (swapped.getD k []).getD k 0
    swapped.mapIdx fun i r ↦
      if i = k then pivotRow
      else List.zipWith (fun a b ↦ a - r.getD k 0 * b) r pivotRow

/-- Rational inverse of a square matrix by Gauss-Jordan elimination over `ℚ`: structural recursion
over the column list, no fuel. Its correctness is not proved and not needed: `krawczykCheck`
verifies `leftInverse * preconditioner = 1`, so any output is sound. A singular matrix leaves a
zero pivot (division by zero is `0`), the inverse identity fails, and the check rejects. -/
def rationalInverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  let start : List (List ℚ) := (List.finRange n).map fun i ↦
    (List.finRange n).map (A i) ++ (List.finRange n).map fun j ↦ if i = j then 1 else 0
  let final := (List.range n).foldl gaussJordanStep start
  fun i j ↦ (final.getD i.val []).getD (n + j.val) 0

/-- Regression: `rationalInverse` inverts a pivoting and a non-pivoting 2 x 2 and the Row04 junction
`[7]` (informational; soundness never depends on it). -/
private def inverseOk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
    decide ((∑ k, A i k * rationalInverse A k j) = if i = j then 1 else 0)

example : inverseOk (Matrix.of ![![2, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℚ) = true := by
  decide +kernel
example : inverseOk (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℚ) = true := by
  decide +kernel
example : inverseOk (Matrix.of ![![7]] : Matrix (Fin 1) (Fin 1) ℚ) = true := by decide +kernel

/-- The generated certificate before the contraction is computed. -/
def krawczykPre {n : ℕ} (E : EnclosureEvaluator n) (boxes : Fin n → RatInterval) :
    KrawczykCert n where
  centre := fun i ↦ ratMid (boxes i)
  radius := fun i ↦ ratHalfWidth (boxes i)
  preconditioner := rationalInverse fun i j ↦ ratMid (E.jacobianOver boxes i j)
  leftInverse := fun i j ↦ ratMid (E.jacobianOver boxes i j)
  residual := E.residualAt boxes
  jacobian := E.jacobianOver boxes
  contraction := 0

/-- The certificate generated from the boxes alone: the contraction is the largest row bound. -/
def krawczykOfBoxes {n : ℕ} (E : EnclosureEvaluator n) (boxes : Fin n → RatInterval) :
    KrawczykCert n :=
  { krawczykPre E boxes with
    contraction := (List.finRange n).foldl
      (fun m i ↦ max m ((krawczykPre E boxes).rowBound i)) 0 }

/-! ## Statements -/

/-- The generated certificate's carrier is exactly the parameter box. -/
theorem krawczykOfBoxes_carrier {n : ℕ} (E : EnclosureEvaluator n) (boxes : Fin n → RatInterval) :
    (krawczykOfBoxes E boxes).carrier = boxCarrier boxes := by
  ext x
  constructor
  · intro h i
    have hi := abs_le.mp (h i)
    simp only [KrawczykCert.realCentre, krawczykOfBoxes, krawczykPre, ratMid, ratHalfWidth,
      Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] at hi
    constructor <;> linarith [hi.1, hi.2]
  · intro h i
    have hi := h i
    simp only [RatInterval.Contains] at hi
    apply abs_le.mpr
    simp only [KrawczykCert.realCentre, krawczykOfBoxes, krawczykPre, ratMid, ratHalfWidth,
      Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat]
    constructor <;> linarith [hi.1, hi.2]

/-- The boxes agree with `CertifiedParameters.Mem`. -/
theorem boxCarrier_eq_mem {n : ℕ} (p : CertifiedParameters n) :
    boxCarrier p.boxes = {x | p.Mem x} := rfl

/-- A checked generated certificate gives a unique zero of `F` in the boxes. -/
theorem krawczykOfBoxes_sound {n : ℕ} (E : EnclosureEvaluator n) (boxes : Fin n → RatInterval)
    (valid : E.Valid boxes) (checked : krawczykCheck (krawczykOfBoxes E boxes) = true)
    (derivative : ∀ x ∈ boxCarrier boxes, HasFDerivWithinAt E.F (E.D x) (boxCarrier boxes) x) :
    ∃! x : Fin n → ℝ, x ∈ boxCarrier boxes ∧ E.F x = 0 := by
  have hc := krawczykOfBoxes_carrier E boxes
  obtain ⟨-, -, -, hrows⟩ := krawczykCheck_spec checked
  have hcen : (krawczykOfBoxes E boxes).realCentre ∈ (krawczykOfBoxes E boxes).carrier := by
    intro i
    rw [sub_self, abs_zero]
    exact Rat.cast_nonneg.mpr (hrows i).1.le
  rw [hc] at hcen
  have key := krawczykCheck_sound checked E.F E.D (by rw [hc]; exact derivative)
    (fun i ↦ E.residual_sound boxes valid hcen i)
    (fun x hx i j ↦ E.jacobian_sound boxes valid x (by rw [← hc]; exact hx) i j)
  rwa [hc] at key

/-- The same for certified parameters, with membership stated as `CertifiedParameters.Mem`. -/
theorem CertifiedParameters.krawczyk_sound {n : ℕ} (E : EnclosureEvaluator n)
    (p : CertifiedParameters n) (valid : E.Valid p.boxes)
    (checked : krawczykCheck (krawczykOfBoxes E p.boxes) = true)
    (derivative : ∀ x, p.Mem x → HasFDerivWithinAt E.F (E.D x) {y | p.Mem y} x) :
    ∃! x : Fin n → ℝ, p.Mem x ∧ E.F x = 0 :=
  krawczykOfBoxes_sound E p.boxes valid checked derivative

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.krawczykOfBoxes_carrier
#print axioms CatalanCore.Uniform.Decay.Machine.krawczykOfBoxes_sound
#print axioms CatalanCore.Uniform.Decay.Machine.CertifiedParameters.krawczyk_sound
#print axioms CatalanCore.Uniform.Decay.Machine.rationalInverse
