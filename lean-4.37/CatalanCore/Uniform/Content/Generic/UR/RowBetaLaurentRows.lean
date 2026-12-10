module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaLaurent
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial

section

variable {K : Type*} [Field K] [NeZero (2 : K)]

noncomputable def betaLaurentMidpoint : LaurentPolynomial K :=
  LaurentPolynomial.C ((2 : K)⁻¹) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

noncomputable def betaLaurentDifference : LaurentPolynomial K :=
  LaurentPolynomial.C ((2 : K)⁻¹) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

/-- The signed Laurent identity for the actual substitution of
G-LOWRANGE Lemma 1. -/
theorem betaLaurentRow (m : ℤ) :
    (Polynomial.eval₂RingHom (LaurentPolynomial.C : K →+* _) betaLaurentMidpoint)
        (Chebyshev.T K m) +
      betaLaurentDifference *
        (Polynomial.eval₂RingHom (LaurentPolynomial.C : K →+* _) betaLaurentMidpoint)
          (Chebyshev.U K (m-1)) = LaurentPolynomial.T m := by
  let a : LaurentPolynomial K := LaurentPolynomial.T 1
  let b : LaurentPolynomial K := LaurentPolynomial.T (-1)
  let d : LaurentPolynomial K := LaurentPolynomial.C ((2 : K)⁻¹)
  have hd : d * 2 = 1 := by
    change LaurentPolynomial.C ((2 : K)⁻¹) * 2 = 1
    rw [← map_ofNat LaurentPolynomial.C 2, ← map_mul, inv_mul_cancel₀ (NeZero.ne _), map_one]
  have hab : a*b = 1 := by
    change LaurentPolynomial.T (R := K) 1 * LaurentPolynomial.T (-1) = _
    rw [← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]
  have hplus : a = betaLaurentMidpoint + betaLaurentDifference := by
    change a = d*(a+b)+d*(a-b)
    calc
      a = (d*2)*a := by rw [hd, one_mul]
      _ = _ := by ring
  have hminus : b = betaLaurentMidpoint - betaLaurentDifference := by
    change b = d*(a+b)-d*(a-b)
    calc
      b = (d*2)*b := by rw [hd, one_mul]
      _ = _ := by ring
  have hm : 2 * (betaLaurentMidpoint : LaurentPolynomial K) = a+b := by
    change 2*(d*(a+b)) = _
    rw [← mul_assoc, mul_comm 2 d, hd, one_mul]
  have hqa : a^2 = 2*betaLaurentMidpoint*a-1 := by
    rw [hm, ← hab]
    ring
  have hqb : b^2 = 2*betaLaurentMidpoint*b-1 := by
    rw [hm, ← hab]
    ring
  change (Chebyshev.T K m).eval₂ LaurentPolynomial.C betaLaurentMidpoint +
    betaLaurentDifference * (Chebyshev.U K (m-1)).eval₂ LaurentPolynomial.C betaLaurentMidpoint = _
  rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map, Chebyshev.map_T, Chebyshev.map_U,
    betaChebLaurent_int _ _ a b hplus hminus hqa hqb]
  cases m with
  | ofNat n =>
    simp [a, LaurentPolynomial.T_pow]
  | negSucc n =>
    rw [if_neg (by omega : ¬ 0 ≤ Int.negSucc n)]
    change (LaurentPolynomial.T (-1) : LaurentPolynomial K)^(n+1) = LaurentPolynomial.T (Int.negSucc n)
    rw [LaurentPolynomial.T_pow]
    congr 1
    omega

/-- Distinct row exponents give independent pairs of Chebyshev
polynomials. Extract the Laurent coefficient with the chosen exponent. -/
theorem betaLaurentRows_independent {ι : Type*} [Fintype ι] (m : ι → ℤ)
    (hm : Function.Injective m) (c : ι → K)
    (hs : (∑ i, C (c i) * Chebyshev.T K (m i)) = 0)
    (hu : (∑ i, C (c i) * Chebyshev.U K (m i-1)) = 0) : c = 0 := by
  classical
  let f : K[X] →+* LaurentPolynomial K :=
    Polynomial.eval₂RingHom LaurentPolynomial.C betaLaurentMidpoint
  let ω : LaurentPolynomial K := betaLaurentDifference
  have hl : (∑ i, LaurentPolynomial.C (c i) * LaurentPolynomial.T (m i)) = 0 := by
    calc
      _ = f (∑ i, C (c i) * Chebyshev.T K (m i)) +
          ω * f (∑ i, C (c i) * Chebyshev.U K (m i-1)) := by
        simp only [map_sum, map_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hc : f (C (c i)) = LaurentPolynomial.C (c i) := Polynomial.eval₂_C _ _
        rw [hc, ← betaLaurentRow (K := K) (m i)]
        change _ * (f _ + ω * f _) = _ + ω * (_ * _)
        ring
      _ = _ := by rw [hs, hu, map_zero, mul_zero, add_zero]
  funext i
  have hi := congrArg (fun P : LaurentPolynomial K => P.coeff (m i)) hl
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hi
  rw [Finset.sum_apply', Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne (fun he => hj (hm he.symm))]
  · simp

end

end CatalanCore.Uniform.Content.Generic.UR
