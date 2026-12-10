module

public import CatalanCore.Linalg.PackedMatrix
public import CatalanCore.GNV.Witness.Binding
public import CatalanCore.GNV.Witness.Stored
public import CatalanCore.GNV.GFamily
public import Mathlib.Tactic.NormNum.Prime

/-!
# Seed `sigma = 0` of G239: the packed-matrix bridge

A matrix over `ZMod 1429` is a list of row words in radix `R` (one digit per entry, all digits
in `[0, 1428]`).  A product row is the list of per-entry packed dot products (`word_dot_mod`).
No data appears here: only the semantic bridge, the structural facts about the companion matrix,
triangular factors and diagonal products, and `BindingCertP`, the binding certificate with a row
permutation for the pivoted `LU` factorisation of the base matrix.
-/

@[expose] public section

open scoped BigOperators
open Polynomial Matrix CatalanCore.Linalg.PackedMatrix
open CatalanMeasure.Parametric CatalanCore.GNV.Witness.PencilW

namespace CatalanCore.GNV.Witness.Seed0

instance fact1429 : Fact (Nat.Prime 1429) := ⟨by norm_num⟩

/-- The radix of the packed rows (odd). -/
def R : ℕ := 1099511627777

theorem R_pos : 0 < R := by decide +kernel

/-! ### Digits and words -/

/-- The first `n` digits of `w`, kernel-strict. -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, w => forceNat w fun x => (x % R) :: dec n (x / R)

theorem dec_succ (n w : ℕ) : dec (n + 1) w = (w % R) :: dec n (w / R) := by
  simp only [dec, forceNat_eq]

theorem dec_length (n w : ℕ) : (dec n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [dec_succ, List.length_cons, ih]

theorem dec_getD (n : ℕ) : ∀ (w j : ℕ), j < n → (dec n w).getD j 0 = w / R ^ j % R := by
  induction n with
  | zero => intro w j hj; omega
  | succ n ih =>
    intro w j hj
    rw [dec_succ]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ, ih _ _ (by omega), pow_succ', ← Nat.div_div_eq_div_mul]

theorem pack_dec (n : ℕ) : ∀ w, w < R ^ n → packNat R (dec n w) = w := by
  induction n with
  | zero =>
    intro w hw
    have : w = 0 := by simpa using hw
    subst this
    rw [dec, packNat_eq_ofDigits, Nat.ofDigits_nil]
  | succ n ih =>
    intro w hw
    have hlt : w / R < R ^ n := by
      rw [Nat.div_lt_iff_lt_mul R_pos]
      rw [pow_succ] at hw
      exact hw
    rw [dec_succ, packNat_eq_ofDigits, Nat.ofDigits_cons, ← packNat_eq_ofDigits, ih _ hlt]
    simpa using Nat.mod_add_div w R

/-! ### Packed matrices -/

/-- The matrix whose row `i` is the digit row of the word `A[i]`. -/
def mx (m n : ℕ) (A : List ℕ) : Matrix (Fin m) (Fin n) (ZMod 1429) :=
  Matrix.of fun i j => ((A.getD i.val 0 / R ^ j.val % R : ℕ) : ZMod 1429)

/-- Well-formedness: `m` rows, each below `R ^ n`, with all `n` digits at most `1428`. -/
def Wf (m n : ℕ) (A : List ℕ) : Prop :=
  A.length = m ∧ ∀ w ∈ A, w < R ^ n ∧ ∀ d ∈ dec n w, d ≤ 1428

def wfb (m n : ℕ) (A : List ℕ) : Bool :=
  A.length == m && A.all fun w => decide (w < R ^ n) && (dec n w).all fun d => decide (d ≤ 1428)

theorem wfb_sound {m n : ℕ} {A : List ℕ} (h : wfb m n A = true) : Wf m n A := by
  simp only [wfb, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun w hw => ⟨(h.2 w hw).1, fun d hd => (h.2 w hw).2 d hd⟩⟩

theorem Wf.getD_mem {m n : ℕ} {A : List ℕ} (h : Wf m n A) {i : ℕ} (hi : i < m) :
    A.getD i 0 ∈ A := by
  have : i < A.length := by rw [h.1]; exact hi
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

/-- The packed reversed column `j` of a list of row words. -/
def colw (A : List ℕ) (j : ℕ) : ℕ := packNat R ((A.map fun w => w / R ^ j % R).reverse)

def colWords (A : List ℕ) (k : ℕ) : List ℕ := (List.range k).map (colw A)

/-- The list of the products of the row word `a` with every packed column, reduced mod `1429`. -/
def rowDots (n a : ℕ) (cw : List ℕ) : List ℕ :=
  forceNat a fun a => forceNat (R ^ (n - 1)) fun D =>
    cw.map fun c => wordProductDigit R D a c % 1429

theorem rowDots_getD (n a : ℕ) (cw : List ℕ) (j : ℕ) (hj : j < cw.length) :
    (rowDots n a cw).getD j 0 = wordProductDigit R (R ^ (n - 1)) a (cw.getD j 0) % 1429 := by
  simp only [rowDots, forceNat_eq]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

theorem map_getD_zero' (f : ℕ → ℕ) (hf : f 0 = 0) (L : List ℕ) (i : ℕ) :
    (L.map f).getD i 0 = f (L.getD i 0) := by
  induction L generalizing i with
  | nil => simp [hf]
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ, ih]

theorem digit_le {n : ℕ} {w : ℕ} (hd : ∀ d ∈ dec n w, d ≤ 1428) {j : ℕ} (hj : j < n) :
    w / R ^ j % R ≤ 1428 := by
  rw [← dec_getD n w j hj]
  apply hd
  rw [List.getD_eq_getElem _ _ (by rw [dec_length]; exact hj)]
  exact List.getElem_mem _

/-- One packed dot product, as a sum over the `n` coordinates. -/
theorem dot_entry {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 232) (a : ℕ) (ha : a < R ^ n)
    (hda : ∀ d ∈ dec n a, d ≤ 1428) (bl : List ℕ) (hbl : bl.length = n)
    (hbd : ∀ d ∈ bl, d ≤ 1428) :
    ((wordProductDigit R (R ^ (n - 1)) a (packNat R bl.reverse) % 1429 : ℕ) : ZMod 1429) =
      ∑ x : Fin n, (((dec n a).getD x.val 0 : ℕ) : ZMod 1429) *
        ((bl.getD x.val 0 : ℕ) : ZMod 1429) := by
  have hsa : (dec n a).sum ≤ n * 1428 := by
    have := List.sum_le_length_nsmul (dec n a) 1428 hda
    rwa [dec_length, smul_eq_mul] at this
  have hsb : bl.sum ≤ n * 1428 := by
    have := List.sum_le_length_nsmul bl 1428 hbd
    rwa [hbl, smul_eq_mul] at this
  have hcarry : (n * 1428) * (n * 1428) < R := by
    have h : n * 1428 ≤ 232 * 1428 := Nat.mul_le_mul_right _ hn
    exact lt_of_le_of_lt (Nat.mul_le_mul h h) (by decide +kernel)
  rw [ZMod.natCast_mod, word_dot_mod 1429 R (R ^ (n - 1)) n (n * 1428) (n * 1428) a
    (packNat R bl.reverse) (dec n a) bl R_pos hn0 (dec_length n a) hbl hsa hsb hcarry rfl
    (pack_dec n a ha) rfl]
  exact (Fin.sum_univ_eq_sum_range (fun x : ℕ => (((dec n a).getD x 0 : ℕ) : ZMod 1429) *
    ((bl.getD x 0 : ℕ) : ZMod 1429)) n).symm

/-- A product of packed matrices, from the per-row dot product lists. -/
theorem mulMx_eq {m n k : ℕ} (hn0 : 0 < n) (hn : n ≤ 232) {A Bw : List ℕ}
    (hA : Wf m n A) (hB : Wf n k Bw) {cw : List ℕ} (hcw : cw = colWords Bw k)
    (E : Matrix (Fin m) (Fin k) (ZMod 1429)) (X : ℕ → List ℕ)
    (hE : ∀ (i : Fin m) (j : Fin k), E i j = (((X i.val).getD j.val 0 : ℕ) : ZMod 1429))
    (h : ∀ i, i < m → rowDots n (A.getD i 0) cw = X i) :
    mx m n A * mx n k Bw = E := by
  ext i j
  rw [hE, ← h i.val i.isLt, Matrix.mul_apply]
  have hcl : cw.length = k := by rw [hcw]; simp [colWords]
  have hj : j.val < cw.length := by rw [hcl]; exact j.isLt
  rw [rowDots_getD _ _ _ _ hj]
  obtain ⟨ha_lt, ha_dig⟩ := hA.2 _ (hA.getD_mem i.isLt)
  have hcj : cw.getD j.val 0 = packNat R ((Bw.map fun w => w / R ^ j.val % R).reverse) := by
    rw [hcw]
    simp only [colWords, colw]
    rw [List.getD_eq_getElem _ _ (by simpa using j.isLt), List.getElem_map, List.getElem_range]
    rfl
  have hbl : (Bw.map fun w => w / R ^ j.val % R).length = n := by simp [hB.1]
  have hbd : ∀ d ∈ Bw.map (fun w => w / R ^ j.val % R), d ≤ 1428 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    exact digit_le (hB.2 w hw).2 j.isLt
  rw [hcj, dot_entry hn0 hn _ ha_lt ha_dig _ hbl hbd]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mx, Matrix.of_apply]
  rw [dec_getD n _ x.val x.isLt, map_getD_zero' _ (by simp) Bw x.val]

/-! ### Entries of packed rows as lists -/

theorem mx_eq_dec {m n : ℕ} (A : List ℕ) (i : Fin m) (j : Fin n) :
    mx m n A i j = (((dec n (A.getD i.val 0)).getD j.val 0 : ℕ) : ZMod 1429) := by
  simp only [mx, Matrix.of_apply]
  rw [dec_getD n _ _ j.isLt]

/-! ### Triangular factors and diagonal products -/

def triLowb (n : ℕ) (A : List ℕ) : Bool :=
  (List.range n).all fun i => decide (A.getD i 0 < R ^ (i + 1))

def triUpb (n : ℕ) (A : List ℕ) : Bool :=
  (List.range n).all fun i => A.getD i 0 % R ^ i == 0

theorem mx_lower {n : ℕ} {A : List ℕ} (h : triLowb n A = true) (i j : Fin n) (hij : i < j) :
    mx n n A i j = 0 := by
  simp only [triLowb, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  have h1 := h i.val i.isLt
  have hj : R ^ (i.val + 1) ≤ R ^ j.val :=
    Nat.pow_le_pow_right R_pos (by have := hij; simp only [Fin.lt_def] at this; omega)
  simp only [mx, Matrix.of_apply]
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le h1 hj)]
  simp

theorem mx_upper {n : ℕ} {A : List ℕ} (h : triUpb n A = true) (i j : Fin n) (hji : j < i) :
    mx n n A i j = 0 := by
  simp only [triUpb, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  have h1 := h i.val i.isLt
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
  have hji' : j.val < i.val := hji
  obtain ⟨e, he⟩ : ∃ e, i.val = j.val + 1 + e := ⟨i.val - j.val - 1, by omega⟩
  have hw : A.getD i.val 0 = R ^ j.val * (R * (R ^ e * c)) := by rw [hc, he]; ring
  simp only [mx, Matrix.of_apply]
  rw [hw, Nat.mul_div_cancel_left _ (pow_pos R_pos _), Nat.mul_mod_right]
  simp

/-- The running product of the diagonal digits, reduced mod `1429`. -/
def diagAcc (A : List ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => forceNat (diagAcc A n) fun a => a * (A.getD n 0 / R ^ n % R) % 1429

theorem diagAcc_cast (A : List ℕ) (n : ℕ) :
    ((diagAcc A n : ℕ) : ZMod 1429) =
      ∏ i ∈ Finset.range n, ((A.getD i 0 / R ^ i % R : ℕ) : ZMod 1429) := by
  induction n with
  | zero => simp [diagAcc]
  | succ n ih =>
    simp only [diagAcc, forceNat_eq, ZMod.natCast_mod, Nat.cast_mul, ih,
      Finset.prod_range_succ]

theorem prod_diag_mx {n : ℕ} (A : List ℕ) :
    ∏ i : Fin n, mx n n A i i = ((diagAcc A n : ℕ) : ZMod 1429) := by
  rw [diagAcc_cast, ← Fin.prod_univ_eq_prod_range (fun i => ((A.getD i 0 / R ^ i % R : ℕ) :
    ZMod 1429)) n]
  rfl

/-! ### Structure of `T * companion` -/

theorem mul_companion_last {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 1429))
    (c : Fin (k + 1) → ZMod 1429) (i : Fin (k + 1)) :
    (T * companion c) i (Fin.last k) = -∑ m, T i m * c m := by
  rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [companion_last]
  ring

theorem mul_companion_shift {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 1429))
    (c : Fin (k + 1) → ZMod 1429) (i j : Fin (k + 1)) (hj : j.val < k) :
    (T * companion c) i j = T i ⟨j.val + 1, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (k + 1))]
  · simp [companion, hj.ne]
  · intro m _ hm
    have hm' : m.val ≠ j.val + 1 := fun h => hm (Fin.ext h)
    simp [companion, hj.ne, hm']
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The certificate with a row permutation -/

/-- `BindingCert` with a row permutation `pi` for the pivoted `LU` factorisation of `B`
(`B` itself has a zero leading minor at this seed). -/
structure BindingCertP (P : Parameters) (p : ℕ) [Fact p.Prime] (σ : ZMod p) (k : ℕ)
    (stored : (ZMod p)[X]) where
  hsize : k + 1 = P.n0 - P.g0
  B : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  L : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  hB : ∀ r c, B r c = bres P p r.val c + σ * bres P p (r.val + 1) c
  hL : ∀ r c, L r c = lres P p r.val c + σ * lres P p (r.val + 1) c
  U : Matrix (Fin P.n0) (Fin (k + 1)) (ZMod p)
  S : Matrix (Fin P.n0) (Fin (k + 1)) (ZMod p)
  V : Matrix (Fin (k + 1)) (Fin P.n0) (ZMod p)
  hUV : L = U * V
  hS : B * S = -U
  T : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  coeff : Fin (k + 1) → ZMod p
  hsim : (V * S) * T = T * companion coeff
  pi : Equiv.Perm (Fin P.n0)
  LB : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  UB : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  hLB : ∀ i j, i < j → LB i j = 0
  hUB : ∀ i j, j < i → UB i j = 0
  hBLU : B.submatrix pi id = LB * UB
  b0 : ZMod p
  hb0 : (((Equiv.Perm.sign pi : ℤˣ) : ℤ) : ZMod p) * ((∏ i, LB i i) * ∏ i, UB i i) = b0
  LT : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  UT : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  hLT : ∀ i j, i < j → LT i j = 0
  hUT : ∀ i j, j < i → UT i j = 0
  hTLU : T = LT * UT
  hTunit : (∏ i, LT i i) * (∏ i, UT i i) ≠ 0
  hstored : stored = C b0 *
    ((X : (ZMod p)[X]) ^ (k + 1) + ∑ i : Fin (k + 1), C (coeff i) * X ^ i.val).reverse

theorem BindingCertP.resSeed_eq {P : Parameters} {p : ℕ} [Fact p.Prime] {σ : ZMod p} {k : ℕ}
    {stored : (ZMod p)[X]} (cert : BindingCertP P p σ k stored) : resSeed P p σ = stored := by
  have hk : k + 1 ≤ P.n0 := by have := cert.hsize; omega
  have hT : cert.T.det ≠ 0 := by
    rw [CatalanCore.GNV.Witness.det_of_LU cert.T cert.LT cert.UT cert.hLT cert.hUT cert.hTLU]
    exact cert.hTunit
  have h1 := thin_pencil_to_companion hk cert.B cert.L cert.U cert.S cert.V cert.T cert.coeff
    cert.hUV cert.hS hT cert.hsim
  have h2 : cert.B.det = cert.b0 := by
    have hd := Matrix.det_permute cert.pi cert.B
    rw [cert.hBLU, CatalanCore.GNV.Witness.det_of_LU (cert.LB * cert.UB) cert.LB cert.UB cert.hLB
      cert.hUB rfl] at hd
    rw [← cert.hb0]
    rcases Int.units_eq_one_or (Equiv.Perm.sign cert.pi) with h | h
    · rw [h] at hd ⊢
      simpa using hd.symm
    · rw [h] at hd ⊢
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hd ⊢
      linear_combination hd
  have hm : resSeedMatrix P p σ = cert.B.map C + (X : (ZMod p)[X]) • cert.L.map C := by
    ext r c
    simp only [resSeedMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, cert.hB, cert.hL, map_add, map_mul]
  unfold resSeed
  rw [hm, h1, h2]
  exact cert.hstored.symm


/-! ### Expected rows of the five products -/

/-- `|i - 21|`: the column of the selector `U` in row `i`. -/
def absd (i : ℕ) : ℕ := if i < 21 then 21 - i else i - 21

/-- The row `i` of `-U`. -/
def negURow (i : ℕ) : List ℕ := (List.range 211).map fun j => if j = absd i then 1428 else 0

/-- The row swap `119 <-> 120` of the pivoted `LU`. -/
def permN (i : ℕ) : ℕ := if i = 119 then 120 else if i = 120 then 119 else i

/-- Row `i` of `T * companion`: the shifted row, then minus its dot product with the coefficients. -/
def compRow (Trows cl : List ℕ) (i : ℕ) : List ℕ :=
  (dec 211 (Trows.getD i 0)).drop 1 ++
    [(1429 - (rowDots 211 (Trows.getD i 0) [packNat R cl.reverse]).headD 0) % 1429]

theorem all_blocks {P : ℕ → Prop} {m : ℕ} (bs : List (ℕ × ℕ))
    (hcov : ∀ i < m, ∃ b ∈ bs, b.1 ≤ i ∧ i < b.1 + b.2)
    (h : ∀ b ∈ bs, ∀ i ∈ List.range' b.1 b.2, P i) : ∀ i < m, P i := by
  intro i hi
  obtain ⟨b, hb, h1, h2⟩ := hcov i hi
  exact h b hb i (List.mem_range'_1.mpr ⟨h1, h2⟩)

end CatalanCore.GNV.Witness.Seed0
