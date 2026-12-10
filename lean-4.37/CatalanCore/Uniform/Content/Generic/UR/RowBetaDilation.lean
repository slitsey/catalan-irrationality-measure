module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDescriptor
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

def betaShapePositions (S : BetaScheme) : Fin 5 → ℚ := ![S.n, S.b, S.q, S.g, S.h]

/-- The exact dilation stride of the compiled rational shape. -/
def betaDilationStride (S : BetaScheme) : ℕ := Finset.univ.lcm fun i : Fin 5 => (betaShapePositions S i).den

theorem betaDilationStride_pos (S : BetaScheme) : 0 < betaDilationStride S := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i _
  exact (betaShapePositions S i).den_ne_zero

theorem betaDen_mul_nat_eq_one_iff (q : ℚ) (N : ℕ) : (q * N).den = 1 ↔ q.den ∣ N := by
  have h := Rat.den_mul_den_eq_den_mul_gcd q (N : ℚ)
  simp only [Rat.den_natCast, Rat.num_natCast, Int.natAbs_mul, Int.natAbs_natCast, mul_one] at h
  constructor
  · intro hN
    rw [hN, one_mul] at h
    have hd : q.den ∣ q.num.natAbs * N := Nat.gcd_eq_right_iff_dvd.mp h.symm
    exact (q.reduced.symm.dvd_mul_left).mp hd
  · intro hN
    have hg := Nat.gcd_eq_right (m := q.num.natAbs * N) (dvd_mul_of_dvd_right hN _)
    rw [hg] at h
    exact Nat.mul_right_cancel q.pos (by simpa only [one_mul] using h.symm)

/-- At scale N the defining finite orders are integral precisely on
the stride progression. This also describes which scales are omitted. -/
theorem betaIntegralDilation_iff (S : BetaScheme) (N : ℕ) :
    betaIntegralDilation S N ↔ betaDilationStride S ∣ N := by
  have h : betaIntegralDilation S N ↔ ∀ i : Fin 5, (betaShapePositions S i).den ∣ N := by
    rw [betaIntegralDilation]
    simp only [betaDen_mul_nat_eq_one_iff]
    constructor
    · intro hs i
      fin_cases i
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2.1
      · exact hs.2.2.2.1
      · exact hs.2.2.2.2
    · intro hs
      exact ⟨hs 0, hs 1, hs 2, hs 3, hs 4⟩
  rw [h, betaDilationStride, Finset.lcm_dvd_iff]
  simp

theorem betaIntegralDilation_mul (S : BetaScheme) (m : ℕ) :
    betaIntegralDilation S (betaDilationStride S * m) :=
  (betaIntegralDilation_iff S _).mpr ⟨m, rfl⟩

end CatalanCore.Uniform.Content.Generic.UR
