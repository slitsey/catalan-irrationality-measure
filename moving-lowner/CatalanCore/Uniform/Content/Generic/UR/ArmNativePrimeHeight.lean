module

public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- A fixed square cutoff exceeds every static shift or coefficient height and
keeps the full native increment range below the first possible double pole. -/
theorem armNative_prime_height (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2) :
    n + 2 * armModeSuffixAt M n < p ^ 2 ∧
      ∀ t ∈ D.collectedTerms,
        |t.1.num| < (p : ℤ) ∧ ¬ p ∣ t.1.den ∧ ¬ p ∣ t.2.2.den ∧
        ∀ k ≤ n + 2 * armModeSuffixAt M n,
          ((t.1.den : ℤ) * ((k + armModeMoveAt M n t.1 : ℕ) : ℤ) + t.1.num).natAbs < p ^ 2 := by
  let H := armModePrimeEnd D M
  have hH : 1 ≤ H := by
    have h := armModeLast_bound D M 1
    simpa only [Nat.mul_one] using (show 1 ≤ 1 + 2 * armModeSuffixAt M 1 by omega).trans h
  have hHsq : H ≤ H ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right H hH
  have hSq : H ^ 2 < p ^ 2 := (Nat.le_mul_of_pos_right _ hn).trans_lt hLarge
  have hHp : H < p := by
    by_contra! h
    exact hSq.not_ge (Nat.pow_le_pow_left h 2)
  have hBound : H * n < p ^ 2 := (Nat.mul_le_mul_right _ hHsq).trans_lt hLarge
  refine ⟨(armModeLast_bound D M n).trans_lt hBound, ?_⟩
  intro t ht
  obtain ⟨hC, hS⟩ := armModeHeight_bounds D M 1 (by decide) t ht
  rw [Nat.mul_one] at hC hS
  have hNum : t.1.num.natAbs ≤ H := (Nat.le_add_right _ _).trans hS
  have hDen : t.1.den ≤ H :=
    (Nat.le_mul_of_pos_right _ (by omega :
      0 < armModeMoveAt M 1 t.1 + (1 + 2 * armModeSuffixAt M 1))).trans
      ((Nat.le_add_left _ _).trans hS)
  have hC' : ¬ p ∣ t.2.2.den :=
    fun h => (hC.trans_lt hHp).not_ge (Nat.le_of_dvd t.2.2.den_pos h)
  have hD' : ¬ p ∣ t.1.den :=
    fun h => (hDen.trans_lt hHp).not_ge (Nat.le_of_dvd t.1.den_pos h)
  have hNum' : |t.1.num| < (p : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hNum.trans_lt hHp
  refine ⟨hNum', hD', hC', ?_⟩
  intro k hk
  have hS' := (armModeHeight_bounds D M n hn t ht).2
  apply lt_of_le_of_lt _ hBound
  calc
    _ ≤ ((t.1.den : ℤ) * ((k + armModeMoveAt M n t.1 : ℕ) : ℤ)).natAbs + t.1.num.natAbs :=
      Int.natAbs_add_le _ _
    _ = t.1.num.natAbs + t.1.den * (armModeMoveAt M n t.1 + k) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      ac_rfl
    _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left hk _)) _).trans hS'

#print axioms armNative_prime_height

end CatalanCore.Uniform.Content.Generic.UR
