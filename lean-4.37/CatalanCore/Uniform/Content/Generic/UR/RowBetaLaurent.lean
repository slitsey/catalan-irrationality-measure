module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial LaurentPolynomial

/-- The Chebyshev decomposition of a positive Laurent monomial.
The hypotheses are the two identities of the Joukowski substitution. -/
theorem betaChebLaurent_nat {R : Type*} [CommRing R] (x ω z : R)
    (hz : z = x+ω) (hquad : z^2 = 2*x*z-1) : ∀ n : ℕ,
    (Chebyshev.T R (n : ℤ)).eval x + ω * (Chebyshev.U R ((n : ℤ)-1)).eval x = z^n
  | 0 => by simp
  | 1 => by simpa [Chebyshev.T_one, Chebyshev.U_zero] using hz.symm
  | n+2 => by
    have hT : Chebyshev.T R ((↑(n+2) : ℤ)) =
        (2*X) * Chebyshev.T R ((↑(n+1) : ℤ)) - Chebyshev.T R (n : ℤ) := by
      simpa [add_assoc] using Chebyshev.T_add_two (R := R) (n : ℤ)
    have hU : Chebyshev.U R ((↑(n+2) : ℤ)-1) =
        (2*X) * Chebyshev.U R ((↑(n+1) : ℤ)-1) - Chebyshev.U R ((n : ℤ)-1) := by
      convert Chebyshev.U_add_two (R := R) ((n : ℤ)-1) using 3 <;> push_cast <;> ring
    rw [hT, hU]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    calc
      _ = 2*x*((Chebyshev.T R ((↑(n+1) : ℤ))).eval x +
          ω * (Chebyshev.U R ((↑(n+1) : ℤ)-1)).eval x) -
          ((Chebyshev.T R (n : ℤ)).eval x + ω * (Chebyshev.U R ((n : ℤ)-1)).eval x) := by ring
      _ = 2*x*z^(n+1)-z^n := by rw [betaChebLaurent_nat x ω z hz hquad (n+1),
        betaChebLaurent_nat x ω z hz hquad n]
      _ = z^(n+2) := by rw [pow_add _ n 2, hquad, pow_succ]; ring

/-- The signed identity used in G-LOWRANGE Lemma 1. -/
theorem betaChebLaurent_int {R : Type*} [CommRing R] (x ω a b : R)
    (ha : a = x+ω) (hb : b = x-ω) (hqa : a^2 = 2*x*a-1) (hqb : b^2 = 2*x*b-1) (m : ℤ) :
    (Chebyshev.T R m).eval x + ω * (Chebyshev.U R (m-1)).eval x =
      if 0 ≤ m then a^m.toNat else b^m.natAbs := by
  cases m with
  | ofNat n => simpa using betaChebLaurent_nat x ω a ha hqa n
  | negSucc n =>
    rw [if_neg (by omega : ¬ 0 ≤ Int.negSucc n)]
    change _ = b^(n+1)
    have h := betaChebLaurent_nat x (-ω) b (by simpa [sub_eq_add_neg] using hb) hqb (n+1)
    rw [show (Int.negSucc n : ℤ) = -((n+1 : ℕ) : ℤ) by omega,
      Chebyshev.T_neg, Chebyshev.U_neg_sub_one]
    simpa [eval_neg, Int.natAbs_neg, Int.natAbs_natCast] using h

end CatalanCore.Uniform.Content.Generic.UR
