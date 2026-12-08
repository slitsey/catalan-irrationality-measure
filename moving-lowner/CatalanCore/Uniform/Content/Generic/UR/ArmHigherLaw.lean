module

public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprNativeRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPolarNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherImbalanceNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotNative

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- Computable constant debit shared by all CL02 candidates. -/
def armHigherDebit (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  max (armCountedDebit D M) (max (armHigherEntryDebit D M) (max (armHigherPolarDebit D M) (max (armHigherImbalanceDebit D M) (max (armHigherFoldDebit D M) (armHigherPivotDebit D M)))))

/-- The CL02 v2 contract, verbatim from the ledger statement. -/
def TranslatedArmContentLaw (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
    ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ) / n
      0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
        (∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
          (n : ℝ) * armHigherDensity D M u (x : ℝ) - (armHigherDebit D M : ℝ) ≤ w) ∧
        ∀ Q ∈ armHigherPivots D M u.val x, armHigherPivotAdmitted D M u.val x Q →
          ∀ ur uc : List ℕ, armHigherFeasible D M u.val x Q ur uc →
            ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
              -(n : ℝ) * (armHigherPivotCharge D M u.val x Q ur uc : ℝ)
                - (armHigherDebit D M : ℝ) ≤ w

private theorem formulaBadOffset_mono (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {a b n : ℕ} (hab : a ≤ b) : armFormulaBad D M a n ⊆ armFormulaBad D M b n := by
  classical
  by_cases hn : n = 0
  · simp [armFormulaBad, hn]
  simp only [armFormulaBad, if_neg hn]
  apply Finset.union_subset_union (Finset.Subset.refl _) ?_
  intro p hp
  obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨k, hk, hp⟩ := Finset.mem_biUnion.mp hp
  have hk' : k + (b - a) ∈ Finset.range (2 * b + 1) := by
    simp only [Finset.mem_range] at hk ⊢
    omega
  refine Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨k + (b - a), hk', ?_⟩⟩
  have he : q.num * (n : ℤ) + ((k + (b - a) : ℕ) : ℤ) - (b : ℤ) =
      q.num * (n : ℤ) + (k : ℤ) - (a : ℤ) := by
    omega
  simpa only [he] using hp

private theorem higherBadOffset_mono (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {a b n : ℕ} (hab : a ≤ b) : armHigherBad D M a n ⊆ armHigherBad D M b n := by
  exact Finset.union_subset_union (formulaBadOffset_mono D M hab) (Finset.Subset.refl _)

private theorem contentWitness_weaken (v : WithTop ℤ) (A : ℝ) (b c : ℕ) (hbc : b ≤ c)
    (h : ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧ A - (b : ℝ) ≤ w) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧ A - (c : ℝ) ≤ w := by
  obtain ⟨w, hw, he⟩ := h
  have hbc' : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
  exact ⟨w, hw, (sub_le_sub_left hbc' A).trans he⟩

private theorem contentWitness_max (v : WithTop ℤ) (a b : ℝ)
    (ha : ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧ a ≤ w)
    (hb : ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧ b ≤ w) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧ max a b ≤ w := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

/-- Assemble the translated arithmetic law from landed K/E/P/I and the explicit F/Q producer conclusions. -/
theorem translatedArm_content_law_of_FQ (D : TranslatedArmDesign) (hD : D.Covers)
    (hFoldBound : ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ) / n
        0 < n → L * n < (p : ℝ)^2 → p ≤ n * armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
          armHigherFoldGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ) * armHigherFold D M u.val (x : ℝ) - (armHigherFoldDebit D M : ℝ) ≤ w)
    (hPivotBound : ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ) / n
        0 < n → L * n < (p : ℝ)^2 → p ≤ n * armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
          ∀ Q ∈ armHigherPivots D M u.val x, armHigherPivotAdmitted D M u.val x Q →
            ∀ ur uc : List ℕ, armHigherFeasible D M u.val x Q ur uc →
              ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
                -(n : ℝ) * (armHigherPivotCharge D M u.val x Q ur uc : ℝ) -
                  (armHigherPivotDebit D M : ℝ) ≤ w) :
    TranslatedArmContentLaw D := by
  classical
  intro M hM
  obtain ⟨oK, lK, hlK, hK⟩ := armCounted_bound D hD M hM
  obtain ⟨oE, lE, hlE, hE⟩ := armHigherEntry_bound D hD M hM
  obtain ⟨oP, lP, hlP, hP⟩ := armHigherPolar_bound D hD M hM
  obtain ⟨oI, lI, hlI, hI⟩ := armHigherImbalance_bound D hD M hM
  obtain ⟨oF, lF, hlF, hF⟩ := hFoldBound M hM
  obtain ⟨oQ, lQ, hlQ, hPivot⟩ := hPivotBound M hM
  let offset := max oK (max oE (max oP (max oI (max oF (oQ)))))
  let L := max lK (max lE (max lP (max lI (max lF (lQ)))))
  refine ⟨offset, L, hlK.trans_le (by simp [L, le_max_iff]), ?_⟩
  intro k p _
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hDel hNode
  let n := armScale D k
  let u := (p : ZMod (armConductor D))
  let x : ℚ := (p : ℚ) / n
  let V := armNativeValuation D M n deleted p
  have smallL {l : ℝ} (hl : l ≤ L) : l * n < (p : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)).trans_lt hLarge
  have good {o : ℕ} (ho : o ≤ offset) : p ∉ armHigherBad D M o n :=
    fun hp => hBad (higherBadOffset_mono D M ho hp)
  have hBase : ∃ w : ℤ, (w : WithTop ℤ) ≤ V ∧
      (n : ℝ) * armModeDensity D M u (x : ℝ) - (armHigherDebit D M : ℝ) ≤ w := by
    apply contentWitness_weaken V _ (armCountedDebit D M) (armHigherDebit D M)
      (by simp [armHigherDebit, le_max_iff])
    simpa only [x, Rat.cast_div, Rat.cast_natCast] using
      hK k p hn (smallL (by simp [L, le_max_iff])) hEnd hConductor
        (good (by simp [offset, le_max_iff])) deleted hDel hNode
  have hEntry : ∃ w : ℤ, (w : WithTop ℤ) ≤ V ∧
      (n : ℝ) * (if armHigherEntryGuard D M u.val (x : ℝ)
        then armHigherEntry D M u.val (x : ℝ) else armModeDensity D M u (x : ℝ)) -
        (armHigherDebit D M : ℝ) ≤ w := by
    by_cases hg : armHigherEntryGuard D M u.val (x : ℝ)
    · simp only [if_pos hg]
      exact contentWitness_weaken V _ (armHigherEntryDebit D M) (armHigherDebit D M)
        (by simp [armHigherDebit, le_max_iff])
        (hE k p hn (smallL (by simp [L, le_max_iff])) hEnd hConductor
          (good (by simp [offset, le_max_iff])) deleted hDel hNode hg)
    · simpa only [if_neg hg] using hBase
  have hPolar : ∃ w : ℤ, (w : WithTop ℤ) ≤ V ∧
      (n : ℝ) * (if armHigherPolarGuard D M u.val (x : ℝ)
        then armHigherPolar D M u.val (x : ℝ) else armModeDensity D M u (x : ℝ)) -
        (armHigherDebit D M : ℝ) ≤ w := by
    by_cases hg : armHigherPolarGuard D M u.val (x : ℝ)
    · simp only [if_pos hg]
      exact contentWitness_weaken V _ (armHigherPolarDebit D M) (armHigherDebit D M)
        (by simp [armHigherDebit, le_max_iff])
        (hP k p hn (smallL (by simp [L, le_max_iff])) hEnd hConductor
          (good (by simp [offset, le_max_iff])) deleted hDel hNode hg)
    · simpa only [if_neg hg] using hBase
  have hImbalance : ∃ w : ℤ, (w : WithTop ℤ) ≤ V ∧
      (n : ℝ) * (if armHigherImbalanceGuard D M u.val (x : ℝ)
        then armHigherImbalance D M u.val (x : ℝ) else armModeDensity D M u (x : ℝ)) -
        (armHigherDebit D M : ℝ) ≤ w := by
    by_cases hg : armHigherImbalanceGuard D M u.val (x : ℝ)
    · simp only [if_pos hg]
      exact contentWitness_weaken V _ (armHigherImbalanceDebit D M) (armHigherDebit D M)
        (by simp [armHigherDebit, le_max_iff])
        (hI k p hn (smallL (by simp [L, le_max_iff])) hEnd hConductor
          (good (by simp [offset, le_max_iff])) deleted hDel hNode hg)
    · simpa only [if_neg hg] using hBase
  have hFold : ∃ w : ℤ, (w : WithTop ℤ) ≤ V ∧
      (n : ℝ) * (if armHigherFoldGuard D M u.val (x : ℝ)
        then armHigherFold D M u.val (x : ℝ) else armModeDensity D M u (x : ℝ)) -
        (armHigherDebit D M : ℝ) ≤ w := by
    by_cases hg : armHigherFoldGuard D M u.val (x : ℝ)
    · simp only [if_pos hg]
      exact contentWitness_weaken V _ (armHigherFoldDebit D M) (armHigherDebit D M)
        (by simp [armHigherDebit, le_max_iff])
        (hF k p hn (smallL (by simp [L, le_max_iff])) hEnd hConductor
          (good (by simp [offset, le_max_iff])) deleted hDel hNode hg)
    · simpa only [if_neg hg] using hBase
  constructor
  · have h := contentWitness_max V _ _ hBase
      (contentWitness_max V _ _ hEntry
        (contentWitness_max V _ _ hPolar (contentWitness_max V _ _ hImbalance hFold)))
    have hdist (a b : ℝ) : (n : ℝ) * max a b - (armHigherDebit D M : ℝ) =
        max ((n : ℝ) * a - (armHigherDebit D M : ℝ))
          ((n : ℝ) * b - (armHigherDebit D M : ℝ)) := by
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n), ← max_sub_sub_right]
    change ∃ w : ℤ, (w : WithTop ℤ) ≤ V ∧
      (n : ℝ) * armHigherDensity D M u (x : ℝ) - (armHigherDebit D M : ℝ) ≤ w
    simpa only [armHigherDensity, hdist] using h
  · intro Q hQ hAdmitted ur uc hFeasible
    exact contentWitness_weaken V _ (armHigherPivotDebit D M) (armHigherDebit D M)
      (by simp [armHigherDebit, le_max_iff])
      (hPivot k p hn (smallL (by simp [L, le_max_iff])) hEnd hConductor
        (good (by simp [offset, le_max_iff])) deleted hDel hNode Q hQ hAdmitted ur uc hFeasible)

#print axioms armHigherDebit
#print axioms translatedArm_content_law_of_FQ

end CatalanCore.Uniform.Content.Generic.UR
