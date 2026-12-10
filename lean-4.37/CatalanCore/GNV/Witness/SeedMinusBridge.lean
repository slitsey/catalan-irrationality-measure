module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import CatalanCore.GNV.Witness.SeedMinusRaw
public meta import Lean.Elab.Tactic.Omega

/-!
# Packed dot products over `ZMod 1429` (seed minus certificate)

A row/column of residues is stored as a raw `List ℕ` together with the natural number
`∑ d_i R^i` (radix `R = 2^40 + 1`, odd, so no literal has an all-zero low word).  One product
`wordProductDigit` recovers a whole dot product `∑ a_i b_i` as a single digit of the product, valid
when the carry bound `(∑ a)(∑ b) < R` holds.  No data appears in this file.
-/

@[expose] public section
open scoped BigOperators
open Polynomial Finset

namespace CatalanCore.GNV.Witness.SeedMinus

abbrev F := ZMod 1429

def radix : ℕ := 1099511627777

/-- Strict normalization at kernel arithmetic boundaries. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

def packNatAux (R : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => forceNat (packNatAux R xs) fun v => forceNat (R * v) fun w => x + w

def packNat (R : ℕ) (xs : List ℕ) : ℕ := forceNat R fun R => packNatAux R xs

theorem packNat_eq_ofDigits (R : ℕ) (xs : List ℕ) : packNat R xs = Nat.ofDigits R xs := by
  have h : ∀ xs, packNatAux R xs = Nat.ofDigits R xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [packNatAux, forceNat_eq, ih, Nat.ofDigits, Nat.cast_id]
  simp only [packNat, forceNat_eq, h]

def wordProductDigit (R D a b : ℕ) : ℕ :=
  forceNat R fun R => forceNat D fun D => forceNat a fun a => forceNat b fun b =>
    forceNat (a * b) fun p => forceNat (p / D) fun q => q % R

theorem wordProductDigit_eq (R D a b : ℕ) : wordProductDigit R D a b = (a * b) / D % R := by
  simp only [wordProductDigit, forceNat_eq]

private theorem head_drop_getD (xs : List ℕ) (i : ℕ) : (xs.drop i).head! = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

private theorem ofDigits_digit (R : ℕ) (hR : 0 < R) (xs : List ℕ)
    (hb : ∀ x ∈ xs, x < R) (i : ℕ) : Nat.ofDigits R xs / R ^ i % R = xs.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i hR xs hb, Nat.ofDigits_mod_eq_head!, head_drop_getD]
  apply Nat.mod_eq_of_lt
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem xs 0 hi]
    exact hb _ (List.getElem_mem hi)
  · rw [List.getD_eq_default xs 0 (by omega)]
    exact hR

private noncomputable def digitsPoly (xs : List ℕ) : ℕ[X] := Nat.ofDigits (X : ℕ[X]) xs

private theorem digitsPoly_coeff (xs : List ℕ) (i : ℕ) :
    (digitsPoly xs).coeff i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [digitsPoly, Nat.ofDigits]
  | cons x xs ih =>
    cases i with
    | zero => simp [digitsPoly, Nat.ofDigits]
    | succ i => simpa only [digitsPoly, Nat.ofDigits, Polynomial.coeff_add,
        Polynomial.coeff_natCast_ite, if_neg (by omega : i + 1 ≠ 0), zero_add,
        Polynomial.coeff_X_mul, List.getD_cons_succ, Nat.cast_id] using ih i

private theorem digitsPoly_eval (R : ℕ) (xs : List ℕ) :
    (digitsPoly xs).eval R = Nat.ofDigits R xs := by
  induction xs with
  | nil => simp [digitsPoly, Nat.ofDigits]
  | cons x xs ih => simpa only [digitsPoly, Nat.ofDigits, Polynomial.eval_add,
      Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_id] using congrArg (fun v => x + R * v) ih

private theorem coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ≤ p.natDegree
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (p.coeff j))
      (Finset.mem_range.mpr (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

private theorem polynomial_digit (R : ℕ) (hR : 0 < R) (p : ℕ[X])
    (hb : ∀ i, p.coeff i < R) (i : ℕ) : p.eval R / R ^ i % R = p.coeff i := by
  let N := p.natDegree + i + 2
  let xs := (List.range N).map p.coeff
  have hcoeff (j : ℕ) : xs.getD j 0 = p.coeff j := by
    by_cases hj : j < N
    · rw [List.getD_eq_getElem xs 0 (by simpa [xs] using hj)]
      simp only [xs, List.getElem_map, List.getElem_range]
    · rw [List.getD_eq_default xs 0 (by simp only [xs, List.length_map, List.length_range]; omega)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hj; omega)).symm
  have hp : digitsPoly xs = p := by
    ext j
    rw [digitsPoly_coeff, hcoeff]
  have he : Nat.ofDigits R xs = p.eval R := by rw [← digitsPoly_eval R xs, hp]
  rw [← he, ofDigits_digit R hR xs ?_, hcoeff]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact hb j

/-- A central coefficient of a packed product is the dot product, provided its carry bound
follows from the two checked `l¹` sums. -/
theorem packed_dot (R n : ℕ) (hR : 0 < R) (hn : 0 < n) (a b : List ℕ)
    (ha : a.length = n) (hb : b.length = n) (hcarry : a.sum * b.sum < R) :
    (packNat R a * packNat R b.reverse) / R ^ (n - 1) % R =
      ∑ i ∈ Finset.range n, a.getD i 0 * b.getD i 0 := by
  let p := digitsPoly a
  let q := digitsPoly b.reverse
  have hcoef (i : ℕ) : (p * q).coeff i < R := by
    apply lt_of_le_of_lt (coeff_le_eval_one (p * q) i)
    simpa only [Polynomial.eval_mul, p, q, digitsPoly_eval, Nat.ofDigits_one,
      List.sum_reverse] using hcarry
  have hd := polynomial_digit R hR (p * q) hcoef (n - 1)
  rw [Polynomial.eval_mul, digitsPoly_eval, digitsPoly_eval] at hd
  rw [packNat_eq_ofDigits, packNat_eq_ofDigits, hd, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hn1 : n - 1 + 1 = n := by omega
  change (∑ k ∈ Finset.range (n - 1 + 1), p.coeff k * q.coeff (n - 1 - k)) = _
  rw [hn1]
  apply Finset.sum_congr rfl
  intro i hi
  rw [digitsPoly_coeff, digitsPoly_coeff]
  have hir : n - 1 - i < b.length := by have := Finset.mem_range.mp hi; omega
  rw [List.getD_reverse (n - 1 - i) hir]
  congr 1
  congr 1
  have := Finset.mem_range.mp hi
  omega

/-- A packed vector: the raw residues (as naturals), its word, and the checked facts. -/
structure Vec (n : ℕ) (rev : Bool) where
  raw : List ℕ
  word : ℕ
  len : raw.length = n
  small : raw.sum ≤ n * 1428
  packed : packNat radix (if rev then raw.reverse else raw) = word

def dotCheck {n : ℕ} (denom : ℕ) (a : Vec n false) (b : Vec n true) : ℕ :=
  wordProductDigit radix denom a.word b.word % 1429

theorem dotSound {n : ℕ} (h0 : 0 < n) (hn : n ≤ 232) (d : ℕ)
    (hd : d = radix ^ (n - 1)) (a : Vec n false) (b : Vec n true) :
    (dotCheck d a b : F) = ∑ i : Fin n, (a.raw.getD i 0 : F) * (b.raw.getD i 0 : F) := by
  have hc : (n * 1428) * (n * 1428) < radix := by
    have h : n * 1428 ≤ 232 * 1428 := Nat.mul_le_mul_right _ hn
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul h h)
    decide
  have ha : packNat radix a.raw = a.word := by simpa using a.packed
  have hb : packNat radix b.raw.reverse = b.word := by simpa using b.packed
  have hdot : wordProductDigit radix d a.word b.word =
      ∑ i ∈ Finset.range n, a.raw.getD i 0 * b.raw.getD i 0 := by
    rw [wordProductDigit_eq, hd, ← ha, ← hb]
    exact packed_dot radix n (by decide) h0 a.raw b.raw a.len b.len
      ((Nat.mul_le_mul a.small b.small).trans_lt hc)
  rw [dotCheck, ZMod.natCast_mod, hdot]
  simp only [Nat.cast_sum, Nat.cast_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => (a.raw.getD i 0 : F) * (b.raw.getD i 0 : F)) n).symm

noncomputable def rowMatrix {n m : ℕ} (rows : Fin m → Vec n false) : Matrix (Fin m) (Fin n) F :=
  fun i k => ((rows i).raw.getD k 0 : F)

noncomputable def colMatrix {n k : ℕ} (cols : List (Vec n true)) (hl : cols.length = k) :
    Matrix (Fin n) (Fin k) F :=
  fun i j => ((cols[j.val]'(by rw [hl]; exact j.isLt)).raw.getD i 0 : F)

/-- One checked row: its vector, the claimed output row, and the packed check against all columns. -/
structure RowCheck (n : ℕ) (cols : List (Vec n true)) (d : ℕ) where
  vec : Vec n false
  out : List ℕ
  ok : cols.map (dotCheck d vec) = out

/-- Whole matrix product from per-row packed checks. -/
theorem product_of_rowChecks {n m k : ℕ} (h0 : 0 < n) (hn : n ≤ 232) (d : ℕ)
    (hd : d = radix ^ (n - 1)) (cols : List (Vec n true)) (hl : cols.length = k)
    (rows : Fin m → RowCheck n cols d) :
    rowMatrix (fun i => (rows i).vec) * colMatrix cols hl =
      Matrix.of fun (i : Fin m) (j : Fin k) => (((rows i).out.getD j.val 0 : ℕ) : F) := by
  ext i j
  rw [Matrix.of_apply]
  have hj : j.val < cols.length := by rw [hl]; exact j.isLt
  have hj' : j.val < (cols.map (dotCheck d (rows i).vec)).length := by simpa using hj
  have he := congrArg (fun l : List ℕ => l.getD j.val 0) (rows i).ok
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map] at he
  rw [Matrix.mul_apply]
  change (∑ x : Fin n, (((rows i).vec.raw.getD x 0 : ℕ) : F) *
    ((cols[j.val]'hj).raw.getD x 0 : F)) = _
  rw [← dotSound h0 hn d hd, he]

end CatalanCore.GNV.Witness.SeedMinus
