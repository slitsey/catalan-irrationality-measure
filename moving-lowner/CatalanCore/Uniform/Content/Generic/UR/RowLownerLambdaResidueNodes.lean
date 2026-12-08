module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- Membership on either side of a cell, with extras starting at r. -/
theorem lownerLambda_compiled_node_mem (r m t b : ℕ) (I : List ℕ) (hb : b < 2) :
    (t : ℤ) ∈ (if b = 0 then rowSet r m I else colSet r m I) ↔
      (t < r ∧ t ∉ I) ∨ (r ≤ t ∧ t < r + 2 * m ∧ (t - r) % 2 = b) := by
  have hrepr : (if b = 0 then rowSet r m I else colSet r m I) =
      coreSet r I ∪ (Finset.range m).image (fun j : ℕ => (r : ℤ) + 2 * j + b) := by
    by_cases hz : b = 0
    · simp [hz, rowSet]
    · have ho : b = 1 := by omega
      simp [ho, colSet]
  rw [hrepr, Finset.mem_union]
  apply or_congr
  · simp [coreSet]
  · simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, he⟩
      have ht : r + 2 * j + b = t := by exact_mod_cast he
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨hlo, hhi, hpar⟩
      refine ⟨(t - r) / 2, by omega, ?_⟩
      exact_mod_cast (show r + 2 * ((t - r) / 2) + b = t by omega)

/-- Because an ordinary prime is odd, the chosen side alternates with
the period index. Changing the starting residue parity transposes it. -/
theorem lownerLambda_compiled_extra_parity {r p σ j b : ℕ}
    (hp : p % 2 = 1) (hb : b < 2) (hr : r ≤ σ + p * j) :
    (σ + p * j - r) % 2 = b ↔ (j % 2 = 0 ↔ (σ + r + b) % 2 = 0) := by
  have ht : r + (σ + p * j - r) = σ + p * j := Nat.add_sub_of_le hr
  have he := congrArg (· % 2) ht
  rw [Nat.add_mod r, Nat.add_mod σ, Nat.mul_mod, hp, one_mul] at he
  rw [Nat.add_mod (σ + r), Nat.add_mod σ]
  omega

end CatalanCore.Uniform.Content.Generic.UR
