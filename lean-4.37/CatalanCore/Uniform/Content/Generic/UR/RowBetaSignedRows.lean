module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaLaurentRows
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaParametricContact
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric

noncomputable section

def betaSignedS (K : Type*) [CommRing K] (P : Parameters) (N r : ℕ) : K[X] :=
  (Chebyshev.T K (CatalanMeasure.Parametric.rowOffset P N r)).reflect (P.C N - 1)

def betaSignedU (K : Type*) [CommRing K] (P : Parameters) (N r : ℕ) : K[X] :=
  (Chebyshev.U K (CatalanMeasure.Parametric.rowOffset P N r - 1)).reflect (P.C N - 1)

private theorem betaReversedRow_eq_reflect {C : ℕ} (f : ℤ[X]) (hd : f.natDegree < C) :
    reversedRow C f = f.reflect (C-1) := by
  ext j
  rw [reversedRow_coeff, coeff_reflect]
  by_cases hj : j < C
  · rw [if_pos hj, revAt_le (by omega : j ≤ C-1)]
  · rw [if_neg hj, revAt_eq_self_of_lt (by omega : C-1 < j),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j)]

private theorem betaSigned_T_abs {K : Type*} [CommRing K] (t : ℤ) :
    Chebyshev.T K t = Chebyshev.T K (t.natAbs : ℤ) := by
  cases t with
  | ofNat n => rfl
  | negSucc n =>
    have h : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    rw [Int.natAbs_negSucc, h, Chebyshev.T_neg]

private theorem betaSigned_U_abs (t : ℤ) :
    Chebyshev.U ℤ (t-1) =
      C t.sign * Chebyshev.U ℤ ((t.natAbs : ℤ)-1) := by
  cases t with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      have h : Int.sign ((n+1 : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by positivity)
      change Chebyshev.U ℤ (((n+1 : ℕ) : ℤ)-1) =
        C (Int.sign ((n+1 : ℕ) : ℤ)) * Chebyshev.U ℤ ((((n+1 : ℕ) : ℤ).natAbs : ℤ)-1)
      rw [Int.natAbs_natCast, h, C_1, one_mul]
  | negSucc n =>
    have h : Int.sign (Int.negSucc n) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    rw [h, Int.natAbs_negSucc, C_neg, C_1, neg_one_mul]
    have hm : Int.negSucc n - 1 = -((n+1 : ℕ) : ℤ)-1 := by omega
    rw [hm, Chebyshev.U_neg_sub_one]

theorem betaSignedS_rowP (P : Parameters) {N r : ℕ}
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) :
    CatalanMeasure.Parametric.rowP P N r = (1-X)^(P.h N) * betaSignedS ℤ P N r := by
  have hd := betaRowDistance_lt_C hg hr
  unfold CatalanMeasure.Parametric.rowP betaSignedS
  have hdeg : (Chebyshev.T ℤ (CatalanMeasure.Parametric.rowDistance P N r : ℤ)).natDegree < P.C N := by
    simpa only [Chebyshev.natDegree_T, Int.natAbs_natCast] using hd
  rw [betaReversedRow_eq_reflect _ hdeg, betaSigned_T_abs (CatalanMeasure.Parametric.rowOffset P N r)]
  rfl

theorem betaSignedU_rowD (P : Parameters) {N r : ℕ}
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) :
    CatalanMeasure.Parametric.rowD P N r = (1-X)^(P.h N) * betaSignedU ℤ P N r := by
  have hd := betaRowDistance_lt_C hg hr
  unfold CatalanMeasure.Parametric.rowD betaSignedU
  have hdeg : (Chebyshev.U ℤ ((CatalanMeasure.Parametric.rowDistance P N r : ℤ)-1)).natDegree < P.C N := by
    rw [Chebyshev.natDegree_U, sub_add_cancel, Int.natAbs_natCast]
    omega
  rw [betaReversedRow_eq_reflect _ hdeg, betaSigned_U_abs (CatalanMeasure.Parametric.rowOffset P N r), reflect_C_mul]
  change C _ * (1-X)^_ * ((Chebyshev.U ℤ (_-1)).reflect _) = (1-X)^_ * (C _ * _)
  rw [mul_assoc, mul_left_comm (C _)]
  rfl

theorem betaSignedRows_integerMap {K : Type*} [CommRing K] (P : Parameters) (N r : ℕ) :
    (betaSignedS ℤ P N r).map (Int.castRingHom K) = betaSignedS K P N r ∧
      (betaSignedU ℤ P N r).map (Int.castRingHom K) = betaSignedU K P N r := by
  constructor
  · unfold betaSignedS
    rw [← reflect_map, Chebyshev.map_T]
  · unfold betaSignedU
    rw [← reflect_map, Chebyshev.map_U]

private theorem betaReflect_sum_C {K ι : Type*} [CommRing K] [Fintype ι]
    (N : ℕ) (a : ι → K) (f : ι → K[X]) :
    (∑ i, C (a i) * f i).reflect N = ∑ i, C (a i) * (f i).reflect N := by
  classical
  ext j
  simp only [coeff_reflect, finsetSum_coeff, coeff_C_mul]

theorem betaSignedRows_independent {K : Type*} [Field K] [NeZero (2 : K)]
    (P : Parameters) (N : ℕ) (c : Fin (P.n N) → K)
    (hS : (∑ r, C (c r) * betaSignedS K P N r) = 0)
    (hU : (∑ r, C (c r) * betaSignedU K P N r) = 0) :
    c = 0 := by
  have hm : Function.Injective (fun (r : Fin (P.n N)) => CatalanMeasure.Parametric.rowOffset P N r) := by
    intro i j h
    apply Fin.ext
    change (i.val : ℤ) - (P.g N : ℤ) = (j.val : ℤ) - (P.g N : ℤ) at h
    exact_mod_cast (show (i.val : ℤ) = (j.val : ℤ) by omega)
  apply betaLaurentRows_independent _ hm c
  · rw [← reflect_eq_zero_iff (N := P.C N - 1), betaReflect_sum_C]
    exact hS
  · rw [← reflect_eq_zero_iff (N := P.C N - 1), betaReflect_sum_C]
    exact hU

end

end CatalanCore.Uniform.Content.Generic.UR
