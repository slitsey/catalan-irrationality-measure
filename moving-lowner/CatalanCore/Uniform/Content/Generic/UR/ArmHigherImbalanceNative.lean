module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaTailFrame
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaTailRounding
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaUniformizer
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

set_option maxHeartbeats 1000000 in
/-- Exact residue-block gain on the native determinant. Paired common
nodes, including every paired deletion, cancel in the residue imbalance. -/
private theorem native_imbalance_debit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) [Fact p.Prime] (hn : 0 < n) (hp₂ : p % 2 = 1)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2) (deleted : List ℕ) :
    let m := armModeSuffixAt M n
    ((((min (m % p) (p - m % p) : ℕ) : ℤ) -
      (((armHigherOrder D + 1) * (n + m) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let v := gaussVal p Unit
  let ϖ : GaussInt p Unit := p
  let P := algebraMap (GaussInt p Unit) (GaussK p Unit) ϖ
  let d := armHigherOrder D
  let hR := fun (z : GaussK p Unit) (hz : 0 ≤ v z) => gaussInt_of_nonneg hz
  have hp : p.Prime := Fact.out
  have hv := gaussVal_padicVal (p := p) (σ := Unit)
  have hP : v P = 1 := lownerPrime_val hp hv
  have hϖ : Irreducible ϖ := lownerLambda_gauss_uniformizer p Unit
  obtain ⟨_, hκ, hA⟩ := armNative_bulk_normal D M hn hLarge
    (fun _ ht => higher_order_bound D ht) deleted
  have hPeq : P = (p : GaussK p Unit) := by simp only [P, ϖ, map_natCast]
  change F.PolarDepth v (p : GaussK p Unit) d at hκ
  change ∀ i j, 0 ≤ v (F.normA (p : GaussK p Unit) d i j) at hA
  rw [← hPeq] at hκ hA
  let A := lownerFirstDigit hR F d hA
  have hsep (i j : Fin F.n) (hs : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ)) : A i j = 0 :=
    lownerFirstDigit_across hv hP gaussInt_val_nonneg hR F d hκ hA i j hs
  have hg := lownerLambda_tail_corank (RatData.ofTerms (armModeTermsAt D M n))
    (betaGaussX p - (armModeOffsetAt D M n : GaussK p Unit)) n
    (armModeSuffixAt M n) deleted hp.pos hp₂ A hsep
  have h := lownerFirstDigit_det hϖ hP gaussInt_val_nonneg hR F d hA
  have hSize : F.n ≤ n + armModeSuffixAt M n := by
    change (rowSet n (armModeSuffixAt M n) deleted).card ≤ _
    rw [rowSet_card]
    have hCore : (coreSet n deleted).card ≤ n := by
      unfold coreSet
      exact card_image_le.trans (card_filter_le _ _ |>.trans_eq (card_range _))
    exact Nat.add_le_add_right hCore _
  rw [armNativeValuation, dif_pos hp]
  apply le_trans _ h
  apply WithTop.coe_le_coe.mpr
  exact sub_le_sub (by exact_mod_cast hg)
    (by exact_mod_cast Nat.mul_le_mul_left (d + 1) hSize)

private theorem tent_nearest (y : ℝ) :
    rowCtTent y = |y - ((⌊y + 1 / 2⌋ : ℤ) : ℝ)| := by
  have h₀ := Int.floor_le y
  have h₁ := Int.lt_floor_add_one y
  by_cases h : Int.fract y < 1 / 2
  · have hk : ⌊y + 1 / 2⌋ = ⌊y⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith, by simp only [Int.fract] at h; linarith⟩
    rw [hk, abs_of_nonneg (by linarith)]
    unfold rowCtTent
    rw [min_eq_left (by linarith : Int.fract y ≤ 1 - Int.fract y)]
    rfl
  · have hk : ⌊y + 1 / 2⌋ = ⌊y⌋ + 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; simp only [Int.fract] at h; linarith, by push_cast; linarith⟩
    rw [hk]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    unfold rowCtTent
    rw [min_eq_right (by linarith : 1 - Int.fract y ≤ Int.fract y)]
    unfold Int.fract
    ring

private theorem native_imbalance_rounding (s : ℝ) (n p m : ℕ)
    (hn : 0 < n) (hp : 0 < p) (hm : |s * n - (m : ℝ)| ≤ 1) :
    (n : ℝ) * |s - ((p : ℝ) / n) * ((⌊s / ((p : ℝ) / n) + 1 / 2⌋ : ℤ) : ℝ)| - 1 ≤
      ((min (m % p) (p - m % p) : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hround := lownerLambda_tent_tail_rounding (y := s * n) m p hp
  have hdiv : s / ((p : ℝ) / n) = (s * n) / p := by field_simp
  have heq : (n : ℝ) * |s - ((p : ℝ) / n) * ((⌊s / ((p : ℝ) / n) + 1 / 2⌋ : ℤ) : ℝ)| =
      (p : ℝ) * rowCtTent ((s * n) / p) := by
    rw [tent_nearest, hdiv]
    let k : ℝ := ((⌊s * n / p + 1 / 2⌋ : ℤ) : ℝ)
    change (n : ℝ) * |s - ((p : ℝ) / n) * k| = (p : ℝ) * |s * n / p - k|
    calc
      _ = |(n : ℝ) * (s - ((p : ℝ) / n) * k)| := by rw [abs_mul, abs_of_pos hn']
      _ = |(p : ℝ) * (s * n / p - k)| := by congr 1; field_simp
      _ = _ := by rw [abs_mul, abs_of_pos hp']
  rw [heq]
  have h := (abs_le.mp (hround.trans hm)).2
  linarith


/-- The nearest-period imbalance formula gives a uniform signed native
bound with one unit of rounding error, for every paired deletion member. -/
theorem armHigherImbalance_native_unit_error (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : armHigherModeGuard D M)
    (u n p : ℕ) [Fact p.Prime] (hn : 0 < n) (hp₂ : p % 2 = 1)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2) (deleted : List ℕ) :
    ∃ w : ℤ,
      (n : ℝ) * armHigherImbalance D M u ((p : ℝ) / n) - 1 ≤ (w : ℝ) ∧
      (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p := by
  let H := armHigherOrder D
  let m := armModeSuffixAt M n
  let gain := min (m % p) (p - m % p)
  let w : ℤ := (gain : ℤ) - (((H + 1) * (n + m) : ℕ) : ℤ)
  have hp : p.Prime := Fact.out
  refine ⟨w, ?_, native_imbalance_debit D M n p hn hp₂ hLarge deleted⟩
  have hs₀ : (0 : ℚ) ≤ armModeRankSuffix M * n :=
    mul_nonneg (armModeRankSuffix_pos M hM).le (by positivity)
  have hs : (m : ℚ) ≤ armModeRankSuffix M * n := Nat.floor_le hs₀
  have hs₁ : armModeRankSuffix M * n < (m : ℚ) + 1 := Nat.lt_floor_add_one _
  have hs' : (m : ℝ) ≤ (armModeRankSuffix M : ℝ) * n := by exact_mod_cast hs
  have hs₁' : (armModeRankSuffix M : ℝ) * n < (m : ℝ) + 1 := by exact_mod_cast hs₁
  have hclose : |(armModeRankSuffix M : ℝ) * n - m| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hr := native_imbalance_rounding (armModeRankSuffix M) n p m hn hp.pos hclose
  have hbase : (n : ℝ) * armHigherEntry D M u ((p : ℝ) / n) ≤
      -(((H + 1) * (n + m) : ℕ) : ℝ) := by
    dsimp [armHigherEntry, H]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs'
      (show 0 ≤ (armHigherOrder D : ℝ) + 1 by positivity)]
  dsimp only [armHigherImbalance, w]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hbase
  change _ ≤ (gain : ℝ) at hr
  nlinarith only [hr, hbase]

/-- On the physical prime window, the fixed squared height absorbs the
unit rounding error into the law's required (n/p)^2 error scale. -/
theorem armHigherImbalance_native (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : armHigherModeGuard D M)
    (u n p : ℕ) [Fact p.Prime] (hn : 0 < n) (hp₂ : p % 2 = 1)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hGuard : armHigherImbalanceGuard D M u ((p : ℝ) / n)) (deleted : List ℕ) :
    ∃ w : ℤ,
      (n : ℝ) * armHigherImbalance D M u ((p : ℝ) / n) -
        (armModePrimeEnd D M : ℝ) ^ 2 * ((n : ℝ) / p) ^ 2 ≤ (w : ℝ) ∧
      (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p := by
  obtain ⟨w, hw, hv⟩ := armHigherImbalance_native_unit_error D M hM u n p hn hp₂ hLarge deleted
  refine ⟨w, le_trans ?_ hw, hv⟩
  have hp : p.Prime := Fact.out
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hEnd : (armHigherSupportEnd D M u : ℝ) ≤ (armModePrimeEnd D M : ℝ) := by
    exact_mod_cast (armModeClass_domain D M u hM).2.2
  have hw' : (p : ℝ) ≤ (armModePrimeEnd D M : ℝ) * n :=
    (div_le_iff₀ hn').mp (hGuard.1.2.2.2.trans hEnd)
  have hr : (1 : ℝ) ≤ (armModePrimeEnd D M : ℝ) * ((n : ℝ) / p) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hp').mpr (by simpa using hw')
  have herr : (1 : ℝ) ≤ (armModePrimeEnd D M : ℝ) ^ 2 * ((n : ℝ) / p) ^ 2 := by
    calc
      1 = (1 : ℝ) ^ 2 := by norm_num
      _ ≤ ((armModePrimeEnd D M : ℝ) * ((n : ℝ) / p)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hr 2
      _ = _ := by ring
  linarith

/-- Explicit constant debit in the CL02 discrete template. -/
def armHigherImbalanceDebit (_D : TranslatedArmDesign) (_M : TranslatedArmMode) : ℕ := 1

/-- I in the uniform per-mode coordinates consumed by CL02 package C. -/
theorem armHigherImbalance_bound (D : TranslatedArmDesign) (hD : D.Covers) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ) / n
        0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
          armHigherImbalanceGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ) * armHigherImbalance D M u.val (x : ℝ) -
              (armHigherImbalanceDebit D M : ℝ) ≤ w := by
  intro M hM
  have hm : armHigherModeGuard D M := hD.2.2.2.2.2 M hM
  let H := armModePrimeEnd D M
  refine ⟨0, ((H : ℝ) + 2) ^ 2, by positivity, ?_⟩
  intro k p _
  dsimp only
  intro hn hLarge _ _ _ deleted _ _ hGuard
  have hNatBig : (H + 2) ^ 2 * armScale D k < p ^ 2 := by exact_mod_cast hLarge
  have hNat : H ^ 2 * armScale D k < p ^ 2 :=
    (Nat.mul_le_mul_right _ (show H ^ 2 ≤ (H + 2) ^ 2 by nlinarith)).trans_lt hNatBig
  have hFour : 4 ≤ (H + 2) ^ 2 * armScale D k :=
    (show 4 ≤ (H + 2) ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hn)
  have hTwo : 2 < p := by nlinarith
  have hp : p.Prime := Fact.out
  have hp₂ : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨w, hw, hv⟩ := armHigherImbalance_native_unit_error D M hm
    (p : ZMod (armConductor D)).val (armScale D k) p hn hp₂ hNat deleted
  refine ⟨w, hv, ?_⟩
  simpa only [armHigherImbalanceDebit, Nat.cast_one, Rat.cast_div, Rat.cast_natCast] using hw

#print axioms armHigherImbalance_bound

#print axioms armHigherImbalance_native_unit_error
#print axioms armHigherImbalance_native

#print axioms native_imbalance_debit

end CatalanCore.Uniform.Content.Generic.UR
