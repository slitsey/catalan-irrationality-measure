module

public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativePrimeHeight
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaUniformizer

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

section Rational

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}

/-- A rational whose actual valuation is nonnegative has a unit
denominator when written in lowest terms. -/
theorem armRat_den_unit {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (q : ℚ) (hq : 0 ≤ v (q : K)) :
    ¬ p ∣ q.den := by
  intro h
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have hN := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn)
    have hd := Nat.dvd_gcd hN h
    rw [q.reduced.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hvn := lownerIntVal_zero hpv q.num hnum
  obtain ⟨j, hj⟩ := h
  have hvd : (1 : WithTop ℤ) ≤ v (q.den : K) := by
    have he : (q.den : K) = (p : K) * (j : K) := by exact_mod_cast hj
    rw [he, AddValuation.map_mul, hP]
    exact le_add_of_nonneg_right (hpv.nat_nonneg j)
  have hmul : (q : K) * (q.den : K) = (q.num : K) := by
    rw [Rat.cast_def]
    exact div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)
  have hh := add_le_add hq hvd
  rw [zero_add, ← AddValuation.map_mul, hmul, hvn] at hh
  exact (not_le_of_gt (by decide : (0 : WithTop ℤ) < 1)) hh

private theorem armRat_of_digit {a : K} (ha : 0 ≤ v a) (b : ℚ)
    (hb : 1 ≤ v (a - (b : K))) : 0 ≤ v (b : K) := by
  have he : a - (a - (b : K)) = (b : K) := by ring
  rw [← he]
  exact v.map_le_sub ha ((by decide : (0 : WithTop ℤ) ≤ 1).trans hb)

/-- Two integral rational digits have integral difference and integral
divided difference when their distinct period indices are less than p. -/
theorem armRat_period_div_den {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (a b : ℚ) (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    (¬ p ∣ (b - a).den) ∧ ¬ p ∣ ((b - a) / ((j : ℚ) - i)).den := by
  have h := v.map_le_sub (lownerRatIntegral hpv b hb) (lownerRatIntegral hpv a ha)
  have hsub : 0 ≤ v ((b - a : ℚ) : K) := by simpa only [Rat.cast_sub] using h
  refine ⟨armRat_den_unit hp hpv hP _ hsub, armRat_den_unit hp hpv hP _ ?_⟩
  by_cases he : i = j
  · simp [he, AddValuation.map_zero]
  · have hGap : |(j : ℤ) - i| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hUnit := lownerIntVal_zero hpv ((j : ℤ) - i) (fun hd =>
      he (Int.ofNat_injective (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hGap)).symm))
    have hUnit' : v ((j : K) - (i : K)) = 0 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using hUnit
    rw [Rat.cast_div, Rat.cast_sub (j : ℚ), Rat.cast_natCast, Rat.cast_natCast,
      div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hUnit', neg_zero, add_zero]
    exact hsub

end Rational

/-- Global actual value digits, including the residues outside the counted
windows. No folded-comparison hypothesis is needed for this identity. -/
theorem armNative_gauss_value_residue (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, a.2.1 ≤ 1) (deleted : List ℕ)
    (t : ℤ) (ht : t.toNat ≤ n + 2 * armModeSuffixAt M n)
    (hIntegral : 0 ≤ gaussVal p Unit
      ((p : GaussK p Unit) ^ 1 * (armNativeFrame D M n deleted (betaGaussX p)).f t)) :
    let V := armNativeValueDigit D M p n 1 t
    ¬ p ∣ V.den ∧
      lownerResidue (fun _ h => gaussInt_of_nonneg h) _ hIntegral =
        lownerQDigit (IsLocalRing.ResidueField (GaussInt p Unit)) V := by
  dsimp only
  let R := GaussInt p Unit
  let K := GaussK p Unit
  let v := gaussVal p Unit
  let hR (x : K) (h : 0 ≤ v x) := gaussInt_of_nonneg h
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let V := armNativeValueDigit D M p n 1 t
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP := lownerPrime_val (R := R) hp hpv
  have hP' : v (p : K) = 1 := by
    simpa only [map_natCast] using hP
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  have hDiff := armNative_value_digit D M hp hpv hP' (by decide : 0 < 1)
    (betaGaussX p) deleted t ht (fun a ha => (hHeight a ha).2.2.1)
    (fun a ha => (hHeight a ha).2.1) (fun a ha j hj => (hHeight a ha).2.2.2 j hj.le)
    (fun a ha _ _ _ => hOrder a ha)
  have hV : 0 ≤ v (V : K) := armRat_of_digit hIntegral V hDiff
  have hDen := armRat_den_unit hp hpv hP' V hV
  refine ⟨hDen, ?_⟩
  exact (lownerResidue_eq_of_sub hR gaussInt_val_nonneg hIntegral hV hDiff).trans
    (lownerRatDigit hR hpv (lownerLambda_gauss_uniformizer p Unit) hP gaussInt_val_nonneg V hDen)

#print axioms armRat_den_unit
#print axioms armRat_period_div_den
#print axioms armNative_gauss_value_residue

end CatalanCore.Uniform.Content.Generic.UR
