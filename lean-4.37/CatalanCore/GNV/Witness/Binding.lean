module

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.Ring
public import CatalanCore.GNV.GTheoremK

@[expose] public section

open Polynomial Matrix
open scoped BigOperators

/-! ## Correctness of the recurrence -/

open Polynomial Finset

namespace Matrix

variable {α : Type*} {k n : ℕ}

/-- The leading `k × k` block of an `n × n` matrix. -/
def wLeadingBlock (M : Matrix (Fin n) (Fin n) α) (h : k ≤ n) : Matrix (Fin k) (Fin k) α :=
  M.submatrix (Fin.castLE h) (Fin.castLE h)

@[simp]
theorem wLeadingBlock_apply (M : Matrix (Fin n) (Fin n) α) (h : k ≤ n) (i j : Fin k) :
    M.wLeadingBlock h i j = M (Fin.castLE h i) (Fin.castLE h j) := rfl

@[simp]
theorem wLeadingBlock_self (M : Matrix (Fin n) (Fin n) α) : M.wLeadingBlock le_rfl = M := rfl

/-- The minor `Hᵢ` formed from `M` by deleting the `i`th row and the last column. -/
abbrev wLastColMinor (M : Matrix (Fin (n + 1)) (Fin (n + 1)) α) (i : Fin n) :
    Matrix (Fin n) (Fin n) α :=
  M.submatrix i.castSucc.succAbove Fin.castSucc

/-- The leading block `Mᵢ` formed from the first `i` rows and columns of `M.wLastColMinor i` is equal
to the leading `i×i` block of `M`. -/
theorem toSquareBlockProp_wLastColMinor (M : Matrix (Fin (n + 1)) (Fin (n + 1)) α) (i : Fin n) :
    ((M.wLastColMinor i).toSquareBlockProp (· < i)).submatrix
      (Fin.castLEquiv i.isLt.le) (Fin.castLEquiv i.isLt.le) =
        M.wLeadingBlock i.castSucc.isLt.le := by
  have hrow (a : Fin i) :
      i.castSucc.succAbove (Fin.castLE i.isLt.le a) = (Fin.castLE i.isLt.le a).castSucc :=
    Fin.succAbove_castSucc_of_lt _ _ a.isLt
  ext a b
  simp [toSquareBlockProp_def, hrow]

/-- The block `Tᵢ` formed from the last `n-1-i` rows and columns of `M.wLastColMinor i` is equal to
rows `[i+1 ... n-1]` and columns `[i ... n-2]` of `M`. -/
theorem toSquareBlockProp_wLastColMinor_not_lt (M : Matrix (Fin (n + 1)) (Fin (n + 1)) α)
    (i : Fin n) : (M.wLastColMinor i).toSquareBlockProp (¬ · < i) =
      of fun a b => M a.val.succ b.val.castSucc := by
  have hrow (a : {j : Fin n // ¬ j < i}) : i.castSucc.succAbove a = a.val.succ :=
    Fin.succAbove_castSucc_of_le _ _ (not_lt.mp a.property)
  ext a b
  simp [toSquareBlockProp_def, hrow]

theorem charmatrix_wLeadingBlock [CommRing α] (M : Matrix (Fin n) (Fin n) α)
    (h : k ≤ n) : (M.wLeadingBlock h).charmatrix = M.charmatrix.wLeadingBlock h := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem IsUpperHessenberg.wLeadingBlock [Zero α] {M : Matrix (Fin n) (Fin n) α}
    (hM : M.IsUpperHessenberg) (h : k ≤ n) : (M.wLeadingBlock h).IsUpperHessenberg := by
  rw [isUpperHessenberg_iff] at hM ⊢
  intro _ _ hij
  exact hM (by simpa [Fin.orderSucc_lt_iff] using hij)

theorem IsUpperHessenberg.wCharmatrix [CommRing α] {M : Matrix (Fin n) (Fin n) α}
    (hM : M.IsUpperHessenberg) : M.charmatrix.IsUpperHessenberg := by
  rw [isUpperHessenberg_iff] at hM ⊢
  intro _ j hij
  rw [charmatrix_apply_ne _ _ _ ((Order.le_succ j).trans_lt hij).ne', hM hij, map_zero, neg_zero]

end Matrix

namespace CatalanCore.GNV.Witness.HessW

open Matrix

variable {R : Type*} [CommRing R]

/-! ## The last-column expansion of the determinant of an upper Hessenberg matrix -/

section Expansion

variable {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)

theorem wLastColMinor_eq_zero (hM : M.IsUpperHessenberg) {i a b : Fin k} (ha : i ≤ a) (hab : b < a) :
    M.wLastColMinor i a b = 0 := by
  rw [wLastColMinor, submatrix_apply, Fin.succAbove_castSucc_of_le i a ha,
    isUpperHessenberg_iff.mp hM]
  simpa only [Fin.orderSucc_castSucc, Fin.succ_lt_succ_iff] using hab

/-- `Tᵢ` is upper triangular, so its determinant is the product of its diagonal. -/
theorem det_toSquareBlockProp_not_lt (hM : M.IsUpperHessenberg) (i : Fin k) :
    ((M.wLastColMinor i).toSquareBlockProp (¬ · < i)).det = ∏ j ∈ Ici i, M j.succ j.castSucc := by
  rw [toSquareBlockProp_wLastColMinor_not_lt, det_of_isUpperTriangular]
  · simp only [of_apply]
    symm
    apply prod_subtype
    simp
  · exact fun a b hab => isUpperHessenberg_iff.mp hM (by simpa [Fin.orderSucc_castSucc] using hab)

/-- `Hᵢ` is block triangular, so `det Hᵢ = det Mᵢ · det Tᵢ`. -/
theorem det_wLastColMinor (hM : M.IsUpperHessenberg) (i : Fin k) :
    (M.wLastColMinor i).det =
      (M.wLeadingBlock i.castSucc.isLt.le).det * ∏ j ∈ Ici i, M j.succ j.castSucc := by
  rw [twoBlockTriangular_det _ (· < i) fun a ha b hb =>
      wLastColMinor_eq_zero M hM (not_lt.mp ha) (hb.trans_le (not_lt.mp ha)),
    ← det_submatrix_equiv_self (Fin.castLEquiv i.isLt.le), toSquareBlockProp_wLastColMinor,
    det_toSquareBlockProp_not_lt M hM i]

/-- The determinant of an upper Hessenberg matrix, expanded along its last column. -/
theorem det_eq_sum_of_isUpperHessenberg (hM : M.IsUpperHessenberg) :
    M.det = M (Fin.last k) (Fin.last k) * (M.wLeadingBlock k.le_succ).det +
      ∑ i : Fin k, M i.castSucc (Fin.last k) *
        ((M.wLeadingBlock i.castSucc.isLt.le).det * ∏ j ∈ Ici i, -M j.succ j.castSucc) := by
  rw [det_succ_column M (Fin.last k), Fin.sum_univ_castSucc, Fin.succAbove_last, add_comm]
  congrm ?_ + ∑ i, ?_
  · rw [Even.neg_one_pow, one_mul]
    · rfl
    · apply Even.add_self
  · rw [det_wLastColMinor M hM, prod_neg, Fin.card_Ici,
      neg_one_pow_congr (n := k - i) (by rw [Nat.even_add, Nat.even_sub i.isLt.le]; exact Iff.comm)]
    ring

end Expansion

variable {n : ℕ}

/-! ## The recurrence computes the characteristic polynomial -/

/-- Computation of the characteristic polynomial of an upper Hessenberg matrix by Laplace expansion
of the determinant of its characteristic matrix. -/
theorem charpoly_isUpperHessenberg {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (hM : M.IsUpperHessenberg) :
    M.charpoly = (X - C (M (Fin.last k) (Fin.last k))) * (M.wLeadingBlock k.le_succ).charpoly -
      ∑ t : Fin k, C (M t.castSucc (Fin.last k) * ∏ j ∈ Ici t, M j.succ j.castSucc) *
        (M.wLeadingBlock t.castSucc.isLt.le).charpoly := by
  have hlast (t : Fin k) : M.charmatrix t.castSucc (Fin.last k) = -C (M t.castSucc (Fin.last k)) :=
    charmatrix_apply_ne _ _ _ (Fin.castSucc_ne_last t)
  have hsub (j : Fin k) : M.charmatrix j.succ j.castSucc = -C (M j.succ j.castSucc) :=
    charmatrix_apply_ne _ _ _ Fin.castSucc_lt_succ.ne'
  simp only [charpoly, charmatrix_wLeadingBlock, det_eq_sum_of_isUpperHessenberg _ hM.wCharmatrix,
    charmatrix_apply_eq, hlast, hsub, neg_neg, C_mul, map_prod, sub_eq_add_neg, ← sum_neg_distrib]
  congrm _ + ∑ t, ?_
  ring


end CatalanCore.GNV.Witness.HessW

namespace CatalanCore.GNV.Witness.PencilW

variable {R : Type*} [CommRing R]

def companion {k : Nat} (c : Fin (k+1) → R) : Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => if j.val = k then -c i else if i.val = j.val + 1 then 1 else 0

theorem companion_hessenberg {k : Nat} (c : Fin (k+1) → R) :
    (companion c).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j h
  have hj := i.isLt
  have hlast : j.val ≠ k := by omega
  unfold companion
  rw [if_neg hlast, if_neg (by omega)]

theorem companion_last {k : Nat} (c : Fin (k+1) → R) (i : Fin (k+1)) :
    companion c i (Fin.last k) = -c i := by simp [companion]

theorem companion_subdiag {k : Nat} (c : Fin (k+1) → R) (i : Fin k) :
    companion c i.succ i.castSucc = 1 := by simp [companion, i.isLt.ne]

theorem leading_companion {k j : Nat} (c : Fin (k+1) → R) (h : j < k+1) :
    ((companion c).wLeadingBlock h.le).charpoly = (X : R[X]) ^ j := by
  let A := (companion c).wLeadingBlock h.le
  have ht : Aᵀ.IsUpperTriangular := by
    intro x y hyx
    have hx : x.val < j := x.isLt
    have hlt : y.val < x.val := hyx
    change (if x.val = k then -(c (Fin.castLE h.le y))
      else if y.val = x.val + 1 then 1 else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  have hz (x : Fin j) : Aᵀ x x = 0 := by
    have hx : x.val < j := x.isLt
    change (if x.val = k then -(c (Fin.castLE h.le x))
      else if x.val = x.val + 1 then 1 else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  change A.charpoly = _
  rw [← Matrix.charpoly_transpose A, Matrix.charpoly_of_isUpperTriangular _ ht]
  have hz' (x : Fin j) : A x x = 0 := by simpa using hz x
  simp [hz']

theorem companion_charpoly {k : Nat} (c : Fin (k+1) → R) :
    (companion c).charpoly = (X : R[X]) ^ (k+1) + ∑ i : Fin (k+1), C (c i) * X ^ i.val := by
  have hlead (i : Fin k) :
      ((companion c).wLeadingBlock i.castSucc.isLt.le).charpoly = (X : R[X]) ^ i.val :=
    leading_companion c i.castSucc.isLt
  rw [CatalanCore.GNV.Witness.HessW.charpoly_isUpperHessenberg _ (companion_hessenberg c)]
  rw [leading_companion c (Nat.lt_succ_self k), Fin.sum_univ_castSucc]
  simp only [companion_last, companion_subdiag, hlead, Fin.val_last, Fin.val_castSucc,
    Finset.prod_const_one, mul_one, map_neg, sub_neg_eq_add, neg_mul, Finset.sum_neg_distrib]
  rw [pow_succ']
  ring

theorem thin_pencil {j k : Nat} (h : k ≤ j)
    (B L : Matrix (Fin j) (Fin j) R)
    (U S : Matrix (Fin j) (Fin k) R) (V : Matrix (Fin k) (Fin j) R)
    (hL : L = U * V) (hS : B * S = -U) :
    (B.map C + (X : R[X]) • L.map C).det =
      (C B.det) * (V * S).charpoly.reverse := by
  have hm : B * (S * V) = -L := by
    rw [← Matrix.mul_assoc, hS, Matrix.neg_mul, ← hL]
  have hneg : (-L).map C = -L.map C := by
    ext i k
    simp
  have hm' : B.map C * (S * V).map C = -L.map C := by
    simpa only [Matrix.map_mul, hneg] using
      congrArg (fun A : Matrix (Fin j) (Fin j) R => A.map C) hm
  have hid : B.map C + (X : R[X]) • L.map C =
      B.map C * (1 - (X : R[X]) • (S * V).map C) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hm', smul_neg, sub_neg_eq_add]
  rw [hid, Matrix.det_mul, ← Matrix.charpolyRev, ← Matrix.reverse_charpoly,
    Matrix.charpoly_mul_comm_of_le S V (by simpa using h), Polynomial.reverse_X_pow_mul]
  exact congrArg (fun y : R[X] => y * (V * S).charpoly.reverse) ((Polynomial.C : R →+* R[X]).map_det B).symm

theorem thin_pencil_to_companion [IsDomain R] {j k : Nat} (hk : k+1 ≤ j)
    (B L : Matrix (Fin j) (Fin j) R)
    (U S : Matrix (Fin j) (Fin (k+1)) R) (V : Matrix (Fin (k+1)) (Fin j) R)
    (T : Matrix (Fin (k+1)) (Fin (k+1)) R) (c : Fin (k+1) → R)
    (hL : L = U * V) (hS : B * S = -U) (hT : T.det ≠ 0)
    (hcomp : (V*S)*T = T*companion c) :
    (B.map C + (X : R[X]) • L.map C).det =
        (C B.det) * ((X : R[X]) ^ (k+1) + ∑ i : Fin (k+1), C (c i) * X ^ i.val).reverse := by
  rw [thin_pencil hk B L U S V hL hS, Matrix.charpoly_eq_of_mul_eq_mul hT hcomp, companion_charpoly]

end CatalanCore.GNV.Witness.PencilW

namespace CatalanCore.GNV.Witness

open CatalanMeasure.Parametric CatalanCore.GNV.Witness.PencilW

/-- Certificate for the seed `resSeed P p σ`: mod-`p` raw rows `B, L` of the pencil, the thin
solve `B S = -U`, the low-rank factorisation `L = U V`, the similarity of `V S` with the companion
matrix of `coeff` through `T`, and `LU` factors (with triangular checks) of `B` and `T`.  The
companion has `k + 1 = n₀ - g₀` coordinates. -/
structure BindingCert (P : Parameters) (p : ℕ) [Fact p.Prime] (σ : ZMod p) (k : ℕ)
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
  LB : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  UB : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  hLB : ∀ i j, i < j → LB i j = 0
  hUB : ∀ i j, j < i → UB i j = 0
  hBLU : B = LB * UB
  b0 : ZMod p
  hb0 : (∏ i, LB i i) * (∏ i, UB i i) = b0
  LT : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  UT : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  hLT : ∀ i j, i < j → LT i j = 0
  hUT : ∀ i j, j < i → UT i j = 0
  hTLU : T = LT * UT
  hTunit : (∏ i, LT i i) * (∏ i, UT i i) ≠ 0
  hstored : stored = C b0 *
    ((X : (ZMod p)[X]) ^ (k + 1) + ∑ i : Fin (k + 1), C (coeff i) * X ^ i.val).reverse

variable {P : Parameters} {p : ℕ} [Fact p.Prime] {σ : ZMod p} {k : ℕ} {stored : (ZMod p)[X]}

theorem det_of_LU {n : ℕ} (A Lm Um : Matrix (Fin n) (Fin n) (ZMod p))
    (hL : ∀ i j, i < j → Lm i j = 0) (hU : ∀ i j, j < i → Um i j = 0) (hA : A = Lm * Um) :
    A.det = (∏ i, Lm i i) * ∏ i, Um i i := by
  rw [hA, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular Lm (fun i j h => hL _ _ h),
    Matrix.det_of_isUpperTriangular (M := Um) (fun i j h => hU _ _ h)]

theorem BindingCert.resSeedMatrix_eq (cert : BindingCert P p σ k stored) :
    resSeedMatrix P p σ = cert.B.map C + (X : (ZMod p)[X]) • cert.L.map C := by
  ext r c
  simp only [resSeedMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, cert.hB, cert.hL, map_add, map_mul]

/-- The generic binding theorem: a certificate whose field identities hold gives
`resSeed P p σ = stored`. -/
theorem BindingCert.resSeed_eq (cert : BindingCert P p σ k stored) :
    resSeed P p σ = stored := by
  have hk : k + 1 ≤ P.n0 := by have := cert.hsize; omega
  have hT : cert.T.det ≠ 0 := by
    rw [det_of_LU cert.T cert.LT cert.UT cert.hLT cert.hUT cert.hTLU]
    exact cert.hTunit
  have h1 := thin_pencil_to_companion hk cert.B cert.L cert.U cert.S cert.V cert.T cert.coeff
    cert.hUV cert.hS hT cert.hsim
  have h2 := det_of_LU cert.B cert.LB cert.UB cert.hLB cert.hUB cert.hBLU
  unfold resSeed
  rw [cert.resSeedMatrix_eq, h1, h2, cert.hb0]
  exact cert.hstored.symm

end CatalanCore.GNV.Witness
