module

public import CatalanCore.Uniform.Content.Generic.HOL.CharTail
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! The raw character-tail Hankel and its Newton change of basis. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix HOL
open scoped fwdDiff

noncomputable section

/-- The finite part of the raw tail moment. -/
def rowCtPrefix (S : KroneckerTail) (k : ℕ) : ℚ :=
  ∑ a ∈ Ico 1 (S.N*k+1), S.char.value a/(a : ℚ)^S.s

/-- The Hankel section in the raw monomial basis. -/
def rowCtHankel {R : Type*} (f : ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => f (i.val+j.val)

def rowCtMoment {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : KroneckerTail) (X : R) (k : ℕ) : R :=
  X-algebraMap ℚ R (rowCtPrefix S k)

def rowCtGram {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : KroneckerTail) (X : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  rowCtHankel (rowCtMoment S X) m

theorem rowCtPrefix_zero (S : KroneckerTail) : rowCtPrefix S 0 = 0 := by simp [rowCtPrefix]

theorem rowCtMoment_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : KroneckerTail) (X : R) : rowCtMoment S X 0 = X := by
  simp [rowCtMoment,rowCtPrefix_zero]

private theorem rowCtChar_add_block (S : KroneckerTail) (hS : S.Covers) (a k : ℕ) :
    S.char.value (a+S.N*k) = S.char.value a := by
  have hq : 1 ≤ S.q := Nat.pos_of_ne_zero (fun h => hS.1 (Int.natAbs_eq_zero.mp h))
  have hdiv : S.q ∣ S.N*k := dvd_mul_of_dvd_left (S.q_dvd_N hS) k
  have hmod : (a+S.N*k)%S.q = a%S.q := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,add_zero,Nat.mod_mod]
  simp only [KroneckerTail.char,max_eq_left hq,hmod]

/-- (F1). Each difference of finite prefixes is the sum over one full
block of cosets. -/
theorem rowCtPrefix_succ_sub (S : KroneckerTail) (hS : S.Covers) (k : ℕ) :
    rowCtPrefix S (k+1)-rowCtPrefix S k =
      ∑ a ∈ Ico 1 (S.N+1), S.char.value a/((S.N*k+a : ℕ) : ℚ)^S.s := by
  let f := fun a : ℕ => S.char.value a/(a : ℚ)^S.s
  have hb : S.N*k+1 ≤ S.N*(k+1)+1 := by rw [Nat.mul_succ]; omega
  have he := Finset.sum_Ico_consecutive f (show 1 ≤ S.N*k+1 by omega) hb
  change (∑ a ∈ Ico 1 (S.N*(k+1)+1),f a)-(∑ a ∈ Ico 1 (S.N*k+1),f a) = _
  rw [← he,add_sub_cancel_left]
  have hs : (∑ a ∈ Ico (S.N*k+1) (S.N*(k+1)+1),f a) =
      ∑ a ∈ Ico 1 (S.N+1),f (a+S.N*k) := by
    simpa only [Nat.mul_succ,add_assoc,add_left_comm,add_comm] using
      (Finset.sum_Ico_add f 1 (S.N+1) (S.N*k)).symm
  rw [hs]
  refine sum_congr rfl fun a _ => ?_
  simp only [f,rowCtChar_add_block S hS]
  rw [Nat.add_comm a (S.N*k)]

section Newton

variable {R : Type*} [CommRing R]

/-- The lower Pascal change from finite differences to the raw moments. -/
def rowCtPascal (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => (i.val.choose j.val : R)

private theorem rowCtPascal_det (m : ℕ) : (rowCtPascal (R := R) m).det = 1 := by
  have h : (rowCtPascal (R := R) m).IsLowerTriangular := by
    intro i j hij
    change (i.val.choose j.val : R) = 0
    have hij' : i.val < j.val := hij
    rw [Nat.choose_eq_zero_of_lt hij',Nat.cast_zero]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [rowCtPascal]

private theorem rowCtNewton_sum (f : ℕ → R) {m : ℕ} (i : Fin m) (t : ℕ) :
    (∑ a : Fin m, (i.val.choose a.val : R)*((fwdDiff 1)^[a.val] f t)) = f (t+i.val) := by
  have h : f (t+i.val) = ∑ a ∈ range (i.val+1), (i.val.choose a : R)*(fwdDiff 1)^[a] f t := by
    simpa only [nsmul_eq_mul,mul_one,Nat.cast_id] using shift_eq_sum_fwdDiff_iter (1 : ℕ) f i.val t
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (i.val.choose a : R)*(fwdDiff 1)^[a] f t) m,h]
  symm
  apply sum_subset (range_mono i.isLt)
  intro a _ ha
  have hi : i.val < a := by simpa only [mem_range,not_lt,Nat.succ_le_iff] using ha
  rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]

/-- Theorem 1, Newton basis congruence for the Hankel of the raw tail. -/
theorem rowCtHankel_newton (f : ℕ → R) (m : ℕ) :
    rowCtHankel f m = rowCtPascal m *
      (rowCtHankel (fun a => (fwdDiff 1)^[a] f 0) m * (rowCtPascal m).transpose) := by
  ext i j
  change f (i.val+j.val) = _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,rowCtPascal,rowCtHankel,Matrix.of_apply]
  have hinner (a : Fin m) :
      (∑ b : Fin m, ((fwdDiff 1)^[a.val+b.val] f 0)*(j.val.choose b.val : R)) =
        (fwdDiff 1)^[a.val] f j.val := by
    calc
      _ = ∑ b : Fin m, (j.val.choose b.val : R)*((fwdDiff 1)^[b.val] ((fwdDiff 1)^[a.val] f) 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [add_comm a.val b.val,Function.iterate_add_apply,mul_comm]
      _ = _ := by simpa only [zero_add] using rowCtNewton_sum ((fwdDiff 1)^[a.val] f) j 0
  simp_rw [hinner]
  rw [rowCtNewton_sum,add_comm]

theorem rowCtHankel_det_newton (f : ℕ → R) (m : ℕ) :
    (rowCtHankel f m).det = (rowCtHankel (fun a => (fwdDiff 1)^[a] f 0) m).det := by
  rw [rowCtHankel_newton,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    rowCtPascal_det,one_mul,mul_one]

end Newton

end

end CatalanCore.Uniform.Content.Generic.UR
