module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The reachable vertices after at most the indicated number of breadth-first
expansions from the given vertex. The computation keeps only vertex sets. -/
def reachableWithin (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 =>
    let prior := reachableWithin x n
    prior ∪ univ.filter (fun y => ∃ z ∈ prior, G.Adj y z)

/-- Membership in a breadth-first layer is exactly the corresponding bounded
walk statement. Walks here point toward the starting vertex. -/
theorem mem_reachableWithin_iff {x y : V} {n : ℕ} :
    y ∈ reachableWithin G x n ↔ ∃ p : G.Walk y x, p.length ≤ n := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      have atStart : y = x := mem_singleton.mp h
      subst y
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact mem_singleton_self _
      | cons adj tail => simp at hp
  | succ n ih =>
    constructor
    · intro h
      rw [reachableWithin, mem_union, mem_filter] at h
      rcases h with old | ⟨_, z, hz, edge⟩
      · obtain ⟨p, small⟩ := ih.mp old
        exact ⟨p, small.trans (Nat.le_succ n)⟩
      · obtain ⟨p, small⟩ := ih.mp hz
        exact ⟨p.cons edge, by simpa using Nat.succ_le_succ small⟩
    · rintro ⟨p, hp⟩
      rw [reachableWithin, mem_union, mem_filter]
      cases p with
      | nil => exact Or.inl (ih.mpr ⟨SimpleGraph.Walk.nil, by simp⟩)
      | @cons _ z _ edge tail =>
        have small : tail.length ≤ n := Nat.le_of_succ_le_succ (by simpa using hp)
        exact Or.inr ⟨mem_univ _, z, ih.mpr ⟨tail, small⟩, edge⟩

/-- On a finite graph the vertex set is reached within the number of vertices,
since any reachable pair has a simple path. -/
theorem mem_reachableWithin_card_iff {x y : V} :
    y ∈ reachableWithin G x (Fintype.card V) ↔ G.Reachable y x := by
  rw [mem_reachableWithin_iff]
  constructor
  · rintro ⟨p, _⟩
    exact ⟨p⟩
  · intro reach
    obtain ⟨p, simple⟩ := reach.exists_isPath
    exact ⟨p, simple.length_lt.le⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.mem_reachableWithin_card_iff
