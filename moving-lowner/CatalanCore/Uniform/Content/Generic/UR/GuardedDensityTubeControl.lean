module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityComparison

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

open Filter

theorem rootTubes_append (as bs : List (ℝ × ℝ)) (n : ℕ) :
    rootTubes (as ++ bs) n = rootTubes as n ∪ rootTubes bs n := by
  induction as with
  | nil => simp [rootTubes]
  | cons a as ih =>
      simpa only [rootTubes, List.foldr_cons, List.cons_append, Finset.union_assoc] using
        (congrArg (fun s => rootTube a.1 a.2 n ∪ s) ih)

/-- An internal finite-root control conclusion, derived structurally rather than supplied as WF. -/
def TubeControl (P : ℕ → ℕ → Prop) : Prop :=
  ∃ gs : List (ℝ × ℝ), (∀ g ∈ gs, 0 ≤ g.2) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p ∉ rootTubes gs n → P n p

theorem TubeControl.of_forall {P : ℕ → ℕ → Prop} (h : ∀ n p, P n p) : TubeControl P :=
  ⟨[], by simp, Eventually.of_forall (fun n p _ => h n p)⟩

theorem TubeControl.imp {P Q : ℕ → ℕ → Prop} (h : TubeControl P)
    (hpq : ∀ n p, P n p → Q n p) : TubeControl Q := by
  obtain ⟨gs, hg, he⟩ := h
  refine ⟨gs, hg, ?_⟩
  filter_upwards [he] with n hn
  intro p hp
  exact hpq n p (hn p hp)

theorem TubeControl.and {P Q : ℕ → ℕ → Prop} (hP : TubeControl P) (hQ : TubeControl Q) :
    TubeControl (fun n p => P n p ∧ Q n p) := by
  classical
  obtain ⟨gs, hg, he⟩ := hP
  obtain ⟨hs, hh, hf⟩ := hQ
  refine ⟨gs ++ hs, ?_, ?_⟩
  · intro g hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hg g hmem
    · exact hh g hmem
  · filter_upwards [he, hf] with n hn hm
    intro p hp
    have hp' : p ∉ rootTubes gs n ∧ p ∉ rootTubes hs n := by
      simpa only [rootTubes_append, Finset.mem_union, not_or] using hp
    exact ⟨hn p hp'.1, hm p hp'.2⟩

theorem TubeControl.all_list {α : Type} (xs : List α) (P : α → ℕ → ℕ → Prop)
    (h : ∀ i ∈ xs, TubeControl (P i)) : TubeControl (fun n p => ∀ i ∈ xs, P i n p) := by
  induction xs with
  | nil => exact TubeControl.of_forall (by simp)
  | cons i xs ih =>
      have hi := h i (by simp)
      have hxs := ih (fun j hj => h j (by simp [hj]))
      apply (hi.and hxs).imp
      intro n p hp j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hp.1
      · exact hp.2 j hj

#print axioms TubeControl.all_list

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
