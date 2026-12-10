module

public import CatalanCore.Uniform.Content.Generic.HOL.CauchyDomain

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.HOL

/-- One translated-arm mode in total-size coordinates, with moves keyed by the pole shift. -/
structure TranslatedArmMode where
  suffix : ℚ
  armMoves : List (ℚ × ℚ) := []

/-- A balanced translated Löwner frame. Terms carry shift, pole order and coefficient. -/
structure TranslatedArmDesign where
  terms : List (ℚ × ℕ × ℚ)
  modes : List TranslatedArmMode
  stride : ℕ := 1
  depth : ℕ := 0

namespace TranslatedArmMode

/-- Read the explicit move at a shift, with zero as the default. -/
def moveOf (M : TranslatedArmMode) (s : ℚ) : ℚ :=
  ((M.armMoves.find? fun a => a.1 == s).map Prod.snd).getD 0

/-- The structural suffix and shift-indexed move guard. -/
def Covers (M : TranslatedArmMode) (shifts : List ℚ) : Prop :=
  0 < M.suffix ∧ M.suffix ≤ 1 / 3 ∧
    ∀ a ∈ M.armMoves, a.1 ∈ shifts ∧ 0 ≤ a.2

instance (M : TranslatedArmMode) (shifts : List ℚ) : Decidable (M.Covers shifts) := by
  unfold Covers
  infer_instance

theorem moveOf_nonneg {M : TranslatedArmMode} {shifts : List ℚ}
    (hM : M.Covers shifts) (s : ℚ) : 0 ≤ M.moveOf s := by
  unfold moveOf
  cases h : M.armMoves.find? (fun a => a.1 == s) with
  | none => simp
  | some a => exact (hM.2.2 _ (List.mem_of_find?_eq_some h)).2

#print axioms moveOf_nonneg

end TranslatedArmMode

namespace TranslatedArmDesign

/-- The uncollected Cauchy source, also used for the definition of a net coefficient. -/
def toCauchy (D : TranslatedArmDesign) : CauchyScheme :=
  ⟨D.terms, []⟩

/-- Combine equal shift and order keys, and discard terms with zero net coefficient. -/
def collectedTerms (D : TranslatedArmDesign) : List (ℚ × ℕ × ℚ) :=
  let keys := (D.terms.map fun t => (t.1, t.2.1)).eraseDups
  (keys.map fun key => (key.1, key.2, D.toCauchy.netCoeff key.1 key.2)).filter
    (fun t => t.2.2 != 0)

/-- Every active shift has exactly one head, irrespective of its active orders. -/
def shifts (D : TranslatedArmDesign) : List ℚ :=
  (D.collectedTerms.map Prod.fst).eraseDups

/-- The widened translated-arm domain, with the same endpoint suffix as the simple arm. -/
def Covers (D : TranslatedArmDesign) : Prop :=
  0 < D.stride ∧ D.collectedTerms ≠ [] ∧ D.modes ≠ [] ∧
    (∀ t ∈ D.collectedTerms, 0 < t.1 ∧ t.1 ≤ 1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 3) ∧
    ((D.collectedTerms.filter fun t => t.2.1 == 1).map fun t => t.2.2).sum = 0 ∧
    ∀ M ∈ D.modes, M.Covers D.shifts

instance (D : TranslatedArmDesign) : Decidable D.Covers := by
  unfold Covers
  infer_instance

theorem mem_collectedTerms_iff (D : TranslatedArmDesign) (s : ℚ) (k : ℕ) (c : ℚ) :
    (s, k, c) ∈ D.collectedTerms ↔
      (∃ t ∈ D.terms, t.1 = s ∧ t.2.1 = k) ∧
      c = D.toCauchy.netCoeff s k ∧ c ≠ 0 := by
  simp only [collectedTerms, List.mem_filter, List.mem_map, List.mem_eraseDups, ne_eq,
    bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨a, n⟩, ⟨t, ht, he⟩, hk⟩, hc⟩
    simp only [Prod.mk.injEq] at he hk
    obtain ⟨rfl, rfl, hcoeff⟩ := hk
    exact ⟨⟨t, ht, he⟩, hcoeff.symm, hc⟩
  · rintro ⟨⟨t, ht, hs, hk⟩, rfl, hc⟩
    exact ⟨⟨(s, k), ⟨t, ht, Prod.ext hs hk⟩, rfl⟩, hc⟩

#print axioms mem_collectedTerms_iff

end TranslatedArmDesign

end CatalanCore.Uniform.Content.Generic.HOL
