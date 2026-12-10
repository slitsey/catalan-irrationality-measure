module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

private theorem armAdjacent_repr (ordinal : ℕ) (lower : LownerCutGroup) (below : List ℕ)
    (rest : List LownerCutGroup) (w : LownerFormulaWindow)
    (hm : w ∈ lownerAdjacentWindows ordinal lower below rest) :
    ∃ pre tail, lower :: rest = pre ++ w.lower :: w.upper :: tail ∧
      ∀ l, w.cutBelow l = true ↔
        l ∈ below ∨ ∃ g ∈ pre ++ [w.lower], l ∈ g.labels := by
  induction rest generalizing ordinal lower below with
  | nil => simp [lownerAdjacentWindows] at hm
  | cons upper rest ih =>
    simp only [lownerAdjacentWindows, List.mem_cons] at hm
    rcases hm with rfl | hm
    · refine ⟨[], rest, rfl, ?_⟩
      intro l
      simp [LownerFormulaWindow.cutBelow, List.contains_iff_mem, or_comm]
    · obtain ⟨pre, tail, hpre, hs⟩ := ih (ordinal + 1) upper (lower.labels ++ below) hm
      refine ⟨lower :: pre, tail, congrArg (lower :: ·) hpre, ?_⟩
      intro l
      rw [hs]
      simp only [List.mem_append, List.cons_append, List.mem_cons]
      constructor
      · rintro ((hl | hb) | ⟨g, hg, hlg⟩)
        · exact Or.inr ⟨lower, Or.inl rfl, hl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨g, Or.inr hg, hlg⟩
      · rintro (hb | ⟨g, rfl | hg, hl⟩)
        · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl hl)
        · exact Or.inr ⟨g, hg, hl⟩

/-- For one of the actual emitted windows, the labels recorded as below
are precisely the groups strictly below a point in the window. -/
theorem armCutWindow_cutBelow (groups : LownerCutGroups) (x y : ℚ) (w : LownerFormulaWindow)
    (hSorted : (groups.bottom :: (groups.interior ++ [groups.top])).Pairwise
      (fun a b => a.form.eval x < b.form.eval x))
    (hm : w ∈ groups.windows) (hl : w.lower.form.eval x < y) (hu : y < w.upper.form.eval x)
    (l : ℕ) :
    w.cutBelow l = true ↔
      ∃ g ∈ groups.bottom :: (groups.interior ++ [groups.top]), l ∈ g.labels ∧ g.form.eval x < y := by
  rw [LownerCutGroups.windows] at hm
  obtain ⟨pre, tail, he, hBelow⟩ := armAdjacent_repr 0 groups.bottom []
    (groups.interior ++ [groups.top]) w hm
  rw [he, List.pairwise_append, List.pairwise_cons] at hSorted
  rw [hBelow, he]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨g, hg, hlg⟩
    rcases List.mem_append.mp hg with hg | hg
    · have hg' := hSorted.2.2 g hg w.lower List.mem_cons_self
      exact ⟨g, List.mem_append_left _ hg, hlg, hg'.trans hl⟩
    · have heq := List.mem_singleton.mp hg
      subst g
      exact ⟨w.lower, List.mem_append_right _ List.mem_cons_self, hlg, hl⟩
  · rintro ⟨g, hg, hlg, hgy⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact ⟨g, List.mem_append_left _ hg, hlg⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨w.lower, List.mem_append_right _ List.mem_cons_self, hlg⟩
      · have hge : w.upper.form.eval x ≤ g.form.eval x := by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hSorted.2.1.2).1 g hg).le
        exact False.elim ((hu.trans_le hge).not_ge hgy.le)

private theorem armAdjacent_lower (ordinal : ℕ) (lower : LownerCutGroup) (below : List ℕ)
    (rest : List LownerCutGroup) (x : ℚ)
    (h : (lower :: rest).Pairwise (fun a b => a.form.eval x < b.form.eval x)) :
    ∀ w ∈ lownerAdjacentWindows ordinal lower below rest, lower.form.eval x ≤ w.lower.form.eval x := by
  intro w hm
  obtain ⟨pre, tail, he, _⟩ := armAdjacent_repr ordinal lower below rest w hm
  cases pre with
  | nil =>
    have hEq : lower = w.lower := (List.cons.inj he).1
    rw [hEq]
  | cons a pre =>
    obtain ⟨hEq, ht⟩ := List.cons.inj he
    subst a
    rw [ht] at h
    exact ((List.pairwise_cons.mp h).1 w.lower (List.mem_append_right _ List.mem_cons_self)).le

private theorem armAdjacent_sorted (ordinal : ℕ) (lower : LownerCutGroup) (below : List ℕ)
    (rest : List LownerCutGroup) (x : ℚ)
    (h : (lower :: rest).Pairwise (fun a b => a.form.eval x < b.form.eval x)) :
    (lownerAdjacentWindows ordinal lower below rest).Pairwise
      (fun a b => a.upper.form.eval x ≤ b.lower.form.eval x) := by
  induction rest generalizing ordinal lower below with
  | nil => simp [lownerAdjacentWindows]
  | cons upper rest ih =>
    have ht := (List.pairwise_cons.mp h).2
    rw [lownerAdjacentWindows, List.pairwise_cons]
    exact ⟨armAdjacent_lower _ upper _ _ x ht, ih _ upper _ ht⟩

/-- Consecutive windows have disjoint open physical interiors. -/
theorem armCutWindows_ordered (groups : LownerCutGroups) (x : ℚ)
    (h : (groups.bottom :: (groups.interior ++ [groups.top])).Pairwise
      (fun a b => a.form.eval x < b.form.eval x)) :
    groups.windows.Pairwise (fun a b => a.upper.form.eval x ≤ b.lower.form.eval x) := by
  rw [LownerCutGroups.windows]
  exact armAdjacent_sorted 0 _ [] _ x h

/-- Each counted window is bounded by two of the ordered groups. -/
theorem armCutWindow_endpoints (groups : LownerCutGroups) (x : ℚ) (w : LownerFormulaWindow)
    (hs : (groups.bottom :: (groups.interior ++ [groups.top])).Pairwise
      (fun a b => a.form.eval x < b.form.eval x)) (hw : w ∈ groups.windows) :
    w.lower ∈ groups.bottom :: (groups.interior ++ [groups.top]) ∧
      w.upper ∈ groups.bottom :: (groups.interior ++ [groups.top]) ∧
      w.lower.form.eval x < w.upper.form.eval x := by
  rw [LownerCutGroups.windows] at hw
  obtain ⟨pre, tail, he, _⟩ := armAdjacent_repr 0 groups.bottom []
    (groups.interior ++ [groups.top]) w hw
  rw [he, List.pairwise_append] at hs
  rw [he]
  exact ⟨List.mem_append_right _ List.mem_cons_self,
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
    (List.pairwise_cons.mp hs.2.1).1 w.upper List.mem_cons_self⟩

/-- Bounds at the two fixed boundary groups control every window. -/
theorem armCutWindow_range (groups : LownerCutGroups) (x : ℚ) (w : LownerFormulaWindow)
    (hs : (groups.bottom :: (groups.interior ++ [groups.top])).Pairwise
      (fun a b => a.form.eval x < b.form.eval x)) (hw : w ∈ groups.windows) :
    groups.bottom.form.eval x ≤ w.lower.form.eval x ∧
      w.lower.form.eval x < w.upper.form.eval x ∧
      w.upper.form.eval x ≤ groups.top.form.eval x := by
  obtain ⟨hL, hU, hLU⟩ := armCutWindow_endpoints groups x w hs hw
  have hSorted : ((groups.bottom :: groups.interior) ++ [groups.top]).Pairwise
      (fun a b => a.form.eval x < b.form.eval x) := by simpa only [List.cons_append] using hs
  have hU' : w.upper ∈ (groups.bottom :: groups.interior) ++ [groups.top] := by
    simpa only [List.cons_append] using hU
  refine ⟨?_, hLU, ?_⟩
  · rcases List.mem_cons.mp hL with he | h
    · rw [he]
    · exact ((List.pairwise_cons.mp hs).1 w.lower h).le
  · rcases List.mem_append.mp hU' with h | h
    · exact ((List.pairwise_append.mp hSorted).2.2 w.upper h _ List.mem_cons_self).le
    · rw [List.mem_singleton.mp h]

/-- The width of one counted parity is half of the physical cut interval. -/
theorem armCutWindow_weight (w : LownerFormulaWindow) (x : ℚ) :
    w.weight.eval x = (w.upper.form.eval x - w.lower.form.eval x) / 2 := by
  simp only [LownerFormulaWindow.weight, Form.eval]
  ring

#print axioms armCutWindow_cutBelow
#print axioms armCutWindows_ordered
#print axioms armCutWindow_range
#print axioms armCutWindow_weight

end CatalanCore.Uniform.Content.Generic.UR
