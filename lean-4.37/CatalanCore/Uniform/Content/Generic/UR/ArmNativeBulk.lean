module

public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeCentre
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativePrimeHeight
public import CatalanCore.Uniform.Content.Generic.UR.RowL4Gauss
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPrefix

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

private theorem armNative_bulk_prefix_height (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p : ℕ} (hn : 0 < n) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (a : ℚ × ℕ × ℚ) (ha : a ∈ D.collectedTerms) (i : ℕ)
    (hi : i ≤ armModeMoveAt M n a.1 + (n + 2 * armModeSuffixAt M n)) :
    ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2 := by
  let H := armModePrimeEnd D M
  have hH : 1 ≤ H := by
    have h := armModeLast_bound D M 1
    simpa only [Nat.mul_one] using (show 1 ≤ 1 + 2 * armModeSuffixAt M 1 by omega).trans h
  have hBound : H * n < p ^ 2 := by
    rw [pow_two] at hLarge
    exact (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right H hH)).trans_lt hLarge
  calc
    _ ≤ ((a.1.den : ℤ) * (i : ℤ)).natAbs + a.1.num.natAbs := Int.natAbs_add_le _ _
    _ = a.1.num.natAbs + a.1.den * i := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, add_comm]
    _ ≤ H * n :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _).trans (armModeHeight_bounds D M n hn a ha).2
    _ < p ^ 2 := hBound

private theorem armNative_gauss_prime (p : ℕ) [Fact p.Prime] :
    gaussVal p Unit (p : GaussK p Unit) = 1 := by
  have hp : p.Prime := Fact.out
  rw [(gaussVal_padicVal p Unit).nat p hp.pos, Nat.Prime.multiplicity_self]
  rfl

/-- The actual native Gauss frame has the normalized elementary valuation
bound at every prime satisfying the fixed square cutoff. -/
theorem armNative_bulk_normal (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p d : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, a.2.1 ≤ d) (deleted : List ℕ) :
    let F := armNativeFrame D M n deleted (betaGaussX p)
    F.BulkRange p ∧ F.PolarDepth (gaussVal p Unit) (p : GaussK p Unit) d ∧
      ∀ i j, 0 ≤ gaussVal p Unit (F.normA (p : GaussK p Unit) d i j) := by
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP := armNative_gauss_prime p
  obtain ⟨hSpan, hHeight⟩ := armNative_prime_height D M hn hp hLarge
  have hDen (a : ℚ × ℕ × ℚ) (ha : a ∈ D.collectedTerms) : ¬ p ∣ a.1.den :=
    (hHeight a ha).2.1
  have hCoeff (a : ℚ × ℕ × ℚ) (ha : a ∈ D.collectedTerms) : ¬ p ∣ a.2.2.den :=
    (hHeight a ha).2.2.1
  have hc := armNative_centre_integral D M (n := n) (e := d + 1) hpv hP (betaGaussX_nonneg p)
    hCoeff (by
      intro a ha i hi
      refine ⟨1, lownerLambda_shift_bulk hp hpv a.1 i (hDen a ha)
        (armNative_bulk_prefix_height D M hn hLarge a ha i (by omega)), ?_⟩
      simpa using Nat.succ_le_succ (hOrder a ha))
  exact armNative_polar D M hp hpv hP (betaGaussX p) deleted hc hCoeff hDen hSpan
    (fun a ha i hi => (hHeight a ha).2.2.2 i hi.le)
    (fun a ha _ _ _ => hOrder a ha)

theorem armNative_bulk_trivial (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p d : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, a.2.1 ≤ d) (deleted : List ℕ) :
    let F := armNativeFrame D M n deleted (betaGaussX p)
    ((-(((d + 1) * F.n : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  dsimp only
  have hp : p.Prime := Fact.out
  obtain ⟨hBulk, hDepth, _⟩ := armNative_bulk_normal D M hn hLarge hOrder deleted
  rw [armNativeValuation, dif_pos hp]
  exact CauchyFrame.v_det_lowner_ge (armNative_gauss_prime p) hp
    (gaussVal_padicVal p Unit) hBulk hDepth

#print axioms armNative_bulk_normal
#print axioms armNative_bulk_trivial

end CatalanCore.Uniform.Content.Generic.UR
