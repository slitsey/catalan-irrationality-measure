module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaSpecialize

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section Rational

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rational normal-form data for one fixed first-digit matrix. The
normal form uses its actual rank. -/
structure LownerLambdaRankNormal (A : Matrix n n ℚ) where
  left : Matrix n n ℚ
  right : Matrix n n ℚ
  e : n ≃ Fin A.rank ⊕ Fin (Fintype.card n - A.rank)
  leftNonzero : left.det ≠ 0
  rightNonzero : right.det ≠ 0
  eq_normal : left * A * right =
    (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℚ) 0 0 0).submatrix e e

noncomputable def lownerLambdaRankNormal (A : Matrix n n ℚ) : LownerLambdaRankNormal A :=
  Classical.choice (by
    obtain ⟨L, R, e, hL, hR, he⟩ := Matrix.exists_rank_normal_form A
    exact ⟨⟨L, R, e, (Matrix.isUnit_iff_isUnit_det L).mp hL |>.ne_zero,
      (Matrix.isUnit_iff_isUnit_det R).mp hR |>.ne_zero, he⟩⟩)

def lownerLambdaMatrixDen {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℚ) : ℕ :=
  Finset.univ.sup fun ij : r × c => (M ij.1 ij.2).den

theorem lownerLambdaMatrixDen_ge {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℚ)
    (i : r) (j : c) : (M i j).den ≤ lownerLambdaMatrixDen M :=
  Finset.le_sup (s := Finset.univ) (f := fun ij : r × c => (M ij.1 ij.2).den)
    (Finset.mem_univ (i, j))

/-- A single fixed height bounds all exceptions to reduction of the
normal form and to invertibility of its two changes of basis. -/
def LownerLambdaRankNormal.exceptionBound {A : Matrix n n ℚ} (N : LownerLambdaRankNormal A) : ℕ :=
  lownerLambdaMatrixDen A + lownerLambdaMatrixDen N.left + lownerLambdaMatrixDen N.right +
    lownerLambdaMatrixDen (N.left * A) + N.left.det.den + N.right.det.den +
    N.left.det.num.natAbs + N.right.det.num.natAbs + 1

end Rational

section Specialization

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}

local notation "k" => IsLocalRing.ResidueField R

private theorem lownerLambda_digit_ne_zero [CharP k p] {z : ℚ} (hz : z ≠ 0)
    (hn : z.num.natAbs < p) (hd : z.den < p) : lownerQDigit k z ≠ 0 := by
  unfold lownerQDigit
  apply div_ne_zero
  · intro he
    have hdvd := (CharP.intCast_eq_zero_iff k p _).mp he
    have hdvd' : p ∣ z.num.natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using h
    have hp := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz)) hdvd'
    omega
  · intro he
    exact (not_le_of_gt hd) (Nat.le_of_dvd z.den_pos ((CharP.cast_eq_zero_iff k p _).mp he))

/-- For primes outside one fixed bound, actual rational rank and residue
rank agree, including for a block of rank less than the smaller side. -/
theorem lownerLambda_rank_specializes {n : Type*} [Fintype n] [DecidableEq n]
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    [CharP k p] {A : Matrix n n ℚ} (N : LownerLambdaRankNormal A)
    (hlarge : N.exceptionBound < p) :
    (A.map (lownerQDigit k)).rank = A.rank := by
  classical
  let Q := lownerQDigit k
  let D : Matrix n n ℚ :=
    (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℚ) 0 0 0).submatrix N.e N.e
  have hadd {d : ℕ} (hk : d ≤ N.exceptionBound) : d < p := hk.trans_lt hlarge
  have hden {M : Matrix n n ℚ} (hM : lownerLambdaMatrixDen M ≤ N.exceptionBound) (i j : n) :
      ¬ p ∣ (M i j).den := by
    intro h
    exact (not_le_of_gt (hadd ((lownerLambdaMatrixDen_ge M i j).trans hM)))
      (Nat.le_of_dvd (M i j).den_pos h)
  have hA := hden (M := A) (by unfold LownerLambdaRankNormal.exceptionBound; omega)
  have hL := hden (M := N.left) (by unfold LownerLambdaRankNormal.exceptionBound; omega)
  have hU := hden (M := N.right) (by unfold LownerLambdaRankNormal.exceptionBound; omega)
  have hLA := hden (M := N.left * A) (by unfold LownerLambdaRankNormal.exceptionBound; omega)
  have hdigit (i j : n) : D i j = 0 ∨ D i j = 1 := by
    unfold D
    change (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℚ) 0 0 0) (N.e i) (N.e j) = 0 ∨ _
    rcases hi : N.e i with a | a <;> rcases hj : N.e j with b | b <;>
      simp [hi, hj, Matrix.one_apply, apply_ite] <;> exact (em _).symm
  have hD (i j : n) : ¬ p ∣ (D i j).den := by
    have hp : 1 < p := by unfold LownerLambdaRankNormal.exceptionBound at hlarge; omega
    rcases hdigit i j with h | h <;> simp [h, hp.ne']
  have hLA' := lownerLambda_specialize_mul hpv hϖ hP hvR hR N.left A (N.left * A) hL hA hLA rfl
  have hnormal := lownerLambda_specialize_mul hpv hϖ hP hvR hR (N.left * A) N.right D hLA hU hD N.eq_normal
  rw [← hLA'] at hnormal
  have hLdet : (N.left.map Q).det ≠ 0 := by
    have hb : N.left.det.den < p := hadd (by unfold LownerLambdaRankNormal.exceptionBound; omega)
    rw [lownerLambda_specialize_det hpv hϖ hP hvR hR N.left hL
      (fun h => (not_le_of_gt hb) (Nat.le_of_dvd N.left.det.den_pos h))]
    exact lownerLambda_digit_ne_zero N.leftNonzero
      (hadd (by unfold LownerLambdaRankNormal.exceptionBound; omega)) hb
  have hUdet : (N.right.map Q).det ≠ 0 := by
    have hb : N.right.det.den < p := hadd (by unfold LownerLambdaRankNormal.exceptionBound; omega)
    rw [lownerLambda_specialize_det hpv hϖ hP hvR hR N.right hU
      (fun h => (not_le_of_gt hb) (Nat.le_of_dvd N.right.det.den_pos h))]
    exact lownerLambda_digit_ne_zero N.rightNonzero
      (hadd (by unfold LownerLambdaRankNormal.exceptionBound; omega)) hb
  have hDmap : D.map Q =
      (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) k) 0 0 0).submatrix N.e N.e := by
    ext i j
    unfold D Q
    change lownerQDigit k ((Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℚ) 0 0 0)
      (N.e i) (N.e j)) = (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) k) 0 0 0)
      (N.e i) (N.e j)
    rcases hi : N.e i with a | a <;> rcases hj : N.e j with b | b <;>
      simp [hi, hj, Matrix.one_apply, apply_ite, lownerQDigit]
  have hrank : (D.map Q).rank = A.rank := by
    rw [hDmap, Matrix.rank_submatrix]
    let B : Matrix (Fin A.rank ⊕ Fin (Fintype.card n - A.rank))
        (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) k :=
      Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) k) 0 0 0
    change B.rank = A.rank
    have hl : (1 : Matrix (Fin A.rank) (Fin A.rank) k).rank = A.rank := by simp
    apply le_antisymm ((CatalanCore.Linalg.rank_fromBlocks_corner_le _).trans_eq hl)
    exact hl.ge.trans (Matrix.rank_submatrix_le B Sum.inl Sum.inl)
  calc
    (A.map Q).rank = (((N.left.map Q) * A.map Q) * N.right.map Q).rank := by
      rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hUdet,
        Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hLdet]
    _ = (D.map Q).rank := congrArg Matrix.rank hnormal
    _ = A.rank := hrank

end Specialization

end CatalanCore.Uniform.Content.Generic.UR
