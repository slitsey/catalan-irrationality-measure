module

import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeBulk
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeC04

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GaussField Finset Copied

private theorem foldl_max_upper (xs : List ℕ) (a B : ℕ) (ha : a ≤ B)
    (h : ∀ b ∈ xs, b ≤ B) : xs.foldl max a ≤ B := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    exact ih (max a b) (max_le ha (h b List.mem_cons_self))
      (fun c hc => h c (List.mem_cons_of_mem b hc))

private theorem polar_cost_upper (S : CauchyScheme) (P : CauchyRankParams)
    (k p H : ℕ) (t u : ℤ) : translatedLownerPolarCost S P k p H t u ≤ H + 1 := by
  unfold translatedLownerPolarCost
  split
  · apply foldl_max_upper _ _ _ (Nat.zero_le _)
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hJ := Nat.le_of_lt_succ (List.mem_range.mp hj)
    split <;> omega
  · have hmax : ((List.range (H + 1)).map fun j =>
        if translatedLownerPolarDigit S P k p j false t ≠
          translatedLownerPolarDigit S P k p j false u then j else 0).foldl max 0 ≤ H := by
      apply foldl_max_upper _ _ _ (Nat.zero_le _)
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hJ := Nat.le_of_lt_succ (List.mem_range.mp hj)
      split <;> omega
    split <;> omega

/-- Private exact debit. The public E theorem will discharge the converted guards from A1. -/
private theorem native_entry_debit
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n p H : ℕ) (hp : p.Prime) [Fact p.Prime] (hn : 0 < n) (deleted : List ℕ)
    (hShare : translatedLownerSharedMoves (armNativePolarSource D)
      (armNativePolarParams D M n) n 0)
    (hOrders : ∀ a ∈ lownerActiveTerms (armNativePolarSource D), a.2 ≤ H)
    (hUnits : ∀ a ∈ lownerActiveTerms (armNativePolarSource D),
      ¬ p ∣ a.1.den ∧ ¬ p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den)
    (hLarge : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2)
    (hBulk : (armNativeFrame D M n deleted (betaGaussX p)).BulkRange p) :
    ((-(((H + 1) * (n + armModeSuffixAt M n) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  letI : Fact p.Prime := ⟨hp⟩
  let F := armNativeFrame D M n deleted (betaGaussX p)
  have hEntry (a b : Fin F.n) : ((-((H + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (F.lowner a b) := by
    have h := native_polarCost_of hp (gaussVal_padicVal p Unit) D hD M hM n H hn
      (betaGaussX p) (betaGaussX_nonneg p) deleted hShare hOrders hUnits hLarge
      (Function.Embedding.refl (Fin F.n)) (Function.Embedding.refl (Fin F.n)) hBulk a b
    exact (translatedLowner_negDebit_anti (polar_cost_upper _ _ _ _ _ _ _)).trans h
  have hDet := arm_c04_det_entry_charge p F.lowner (H + 1) hEntry
  have hSize : F.n ≤ n + armModeSuffixAt M n := by
    change (rowSet n (armModeSuffixAt M n) deleted).card ≤ _
    rw [rowSet_card]
    have hCore : (coreSet n deleted).card ≤ n := by
      unfold coreSet
      exact card_image_le.trans (card_filter_le _ _ |>.trans_eq (card_range _))
    exact Nat.add_le_add_right hCore _
  rw [armNativeValuation, dif_pos hp]
  apply le_trans _ hDet
  apply WithTop.coe_le_coe.mpr
  apply neg_le_neg
  exact_mod_cast Nat.mul_le_mul_left (H + 1) hSize

#print axioms native_entry_debit

private theorem higher_order_bound (D : TranslatedArmDesign) {t : ℚ × ℕ × ℚ}
    (ht : t ∈ D.collectedTerms) : t.2.1 ≤ armHigherOrder D := by
  simpa only [List.foldl_map, armHigherOrder] using
    (le_foldl_max_mem (D.collectedTerms.map fun t => t.2.1) 0
      (List.mem_map_of_mem (f := fun t => t.2.1) ht))

/-- The entry formula bounds every native deletion member throughout the
fixed bulk range. Its validity does not require the structured-support row. -/
theorem armHigherEntry_native (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : armHigherModeGuard D M) (u n p : ℕ) [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2) (deleted : List ℕ) :
    ∃ w : ℤ,
      (n : ℝ) * armHigherEntry D M u ((p : ℝ) / n) ≤ (w : ℝ) ∧
      (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p := by
  let H := armHigherOrder D
  let m := armModeSuffixAt M n
  let w : ℤ := -(((H + 1) * (n + m) : ℕ) : ℤ)
  refine ⟨w, ?_, ?_⟩
  · have hs : (m : ℚ) ≤ armModeRankSuffix M * n :=
      Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (by positivity))
    have hs' : (m : ℝ) ≤ (armModeRankSuffix M : ℝ) * n := by exact_mod_cast hs
    dsimp [w, H, armHigherEntry]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs'
      (show 0 ≤ (armHigherOrder D : ℝ) + 1 by positivity)]
  · let F := armNativeFrame D M n deleted (betaGaussX p)
    have hSize : F.n ≤ n + m := by
      change (rowSet n m deleted).card ≤ _
      rw [rowSet_card]
      have hCore : (coreSet n deleted).card ≤ n := by
        unfold coreSet
        exact card_image_le.trans (card_filter_le _ _ |>.trans_eq (card_range _))
      exact Nat.add_le_add_right hCore _
    have hDet := armNative_bulk_trivial D M hn hLarge (fun _ ht => higher_order_bound D ht) deleted
    apply le_trans _ hDet
    apply WithTop.coe_le_coe.mpr
    apply neg_le_neg
    exact_mod_cast Nat.mul_le_mul_left (H + 1) hSize

#print axioms armHigherEntry_native

/-- Explicit constant debit in the CL02 discrete template. -/
def armHigherEntryDebit (_D : TranslatedArmDesign) (_M : TranslatedArmMode) : ℕ := 0

/-- E in the uniform per-mode coordinates consumed by CL02 package C. -/
theorem armHigherEntry_bound (D : TranslatedArmDesign) (hD : D.Covers) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ) / n
        0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
          armHigherEntryGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ) * armHigherEntry D M u.val (x : ℝ) -
              (armHigherEntryDebit D M : ℝ) ≤ w := by
  intro M hM
  have hm : armHigherModeGuard D M := hD.2.2.2.2.2 M hM
  have hH : 0 < armModePrimeEnd D M := by
    have h := armModeLast_bound D M 1
    omega
  refine ⟨0, (armModePrimeEnd D M : ℝ) ^ 2, by positivity, ?_⟩
  intro k p _
  dsimp only
  intro hn hLarge _ _ _ deleted _ _ _
  have hNat : (armModePrimeEnd D M) ^ 2 * armScale D k < p ^ 2 := by
    exact_mod_cast hLarge
  obtain ⟨w, hw, hv⟩ := armHigherEntry_native D M hm
    (p : ZMod (armConductor D)).val (armScale D k) p hn hNat deleted
  refine ⟨w, hv, ?_⟩
  simpa only [armHigherEntryDebit, Nat.cast_zero, sub_zero, Rat.cast_div, Rat.cast_natCast] using hw

#print axioms armHigherEntry_bound

end CatalanCore.Uniform.Content.Generic.UR
