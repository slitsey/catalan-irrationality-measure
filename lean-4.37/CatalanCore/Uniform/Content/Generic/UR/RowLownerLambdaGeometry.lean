module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaScale

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

theorem lownerLambda_core_card (r : ℕ) (I : List ℕ) :
    (coreSet r I).card = ((Finset.range r) \ I.toFinset).card := by
  classical
  have h : (Finset.range r).filter (fun t => t ∉ I) = (Finset.range r) \ I.toFinset := by
    ext t
    simp
  unfold coreSet
  rw [h]
  exact Finset.card_image_of_injective _ (show Function.Injective (fun n : ℕ => (n : ℤ))
    from Int.ofNat_injective)

/-- The actual side length differs from max(n,m) only by undeleted
padding from the fixed list I. -/
theorem lownerLambda_cell_card_bounds (g : FrameGeometry) (n : ℕ) :
    let r := (g.cell n).1
    let m := (g.cell n).2
    max n m ≤ (rowSet r m g.I).card ∧
      (rowSet r m g.I).card ≤ max n m + g.I.toFinset.card := by
  let m := (g.cell n).2
  let r := (g.cell n).1
  let D := g.I.toFinset
  have hr : r = n - m + D.card := rfl
  have hs := Finset.card_sdiff_add_card_inter (Finset.range r) D
  rw [Finset.card_range] at hs
  have hd : (Finset.range r ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  change max n m ≤ (rowSet r m g.I).card ∧ (rowSet r m g.I).card ≤ max n m + D.card
  rw [rowSet_card, lownerLambda_core_card]
  change max n m ≤ (Finset.range r \ D).card + m ∧
    (Finset.range r \ D).card + m ≤ max n m + D.card
  omega

/-- Exact occupied interval of the untranslated frame before deletions. -/
theorem lownerLambda_node_bounds {K : Type*} [Field K] (D : RatData K) (x : K)
    (r m : ℕ) (I : List ℕ) {t : ℤ} (ht : t ∈ (frameOfCell D x r m I).nodes) :
    0 ≤ t ∧ t < (r + 2 * m : ℕ) := by
  have hcore {t : ℤ} (h : t ∈ coreSet r I) : 0 ≤ t ∧ t < (r + 2 * m : ℕ) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    have har := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    constructor <;> omega
  rcases Finset.mem_union.mp ht with h | h
  · rw [frameOfCell_R, rowSet] at h
    rcases Finset.mem_union.mp h with h | h
    · exact hcore h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      have hm := Finset.mem_range.mp ha
      constructor <;> omega
  · rw [frameOfCell_C, colSet] at h
    rcases Finset.mem_union.mp h with h | h
    · exact hcore h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      have hm := Finset.mem_range.mp ha
      constructor <;> omega

/-- A bound uniform in scale for the occupied interval. -/
theorem lownerLambda_cell_height_growth (g : FrameGeometry) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, (g.cell n).1 + 2 * (g.cell n).2 ≤ C * (n + 1) := by
  let A := ⌈max (0 : ℚ) g.a⌉₊
  let h := g.I.toFinset.card
  refine ⟨1 + 2 * A + h, by omega, ?_⟩
  intro n
  have ha : g.a ≤ (A : ℚ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hm : (g.cell n).2 ≤ A * n := by
    change ⌊g.a * (n : ℚ)⌋₊ ≤ _
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
  let m := (g.cell n).2
  change m ≤ A * n at hm
  change n - m + h + 2 * m ≤ _
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  omega

end CatalanCore.Uniform.Content.Generic.UR
