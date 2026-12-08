module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityTubeControl

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

theorem rootTube_mem_iff (ρ R : ℝ) (n p : ℕ) (hp : 0 < p) :
    p ∈ rootTube ρ R n ↔ |(p : ℝ) - (n : ℝ) * ρ| ≤ R := by
  constructor
  · intro h
    obtain ⟨z, hz, hzp⟩ := Finset.mem_image.mp h
    have hz' : z = (p : ℤ) := by omega
    subst z
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hz
    have hlR : (n : ℝ) * ρ - R ≤ (p : ℝ) := by
      simpa only [Int.cast_natCast] using Int.ceil_le.mp hl
    have huR : (p : ℝ) ≤ (n : ℝ) * ρ + R := by
      simpa only [Int.cast_natCast] using Int.le_floor.mp hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact mem_rootTube

theorem rootTubes_mem_iff (gs : List (ℝ × ℝ)) (n p : ℕ) (hp : 0 < p) :
    p ∈ rootTubes gs n ↔ ∃ g ∈ gs, |(p : ℝ) - (n : ℝ) * g.1| ≤ g.2 := by
  classical
  induction gs with
  | nil => simp [rootTubes]
  | cons g gs ih =>
      change (p ∈ rootTube g.1 g.2 n ∪ rootTubes gs n) ↔ _
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact ⟨g, by simp, (rootTube_mem_iff g.1 g.2 n p hp).mp h⟩
        · obtain ⟨a, ha, hav⟩ := ih.mp h
          exact ⟨a, List.mem_cons_of_mem g ha, hav⟩
      · rintro ⟨a, ha, hav⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Finset.mem_union.mpr (Or.inl (mem_rootTube hav))
        · exact Finset.mem_union.mpr (Or.inr (ih.mpr ⟨a, ha, hav⟩))

/-- Exactly the primes in the consumer's window lying in one of the explicit guard tubes. -/
noncomputable def guardBadPrimes (a : ℝ) (gs : List (ℝ × ℝ)) (n : ℕ) : Finset ℕ :=
  (primeWindow a n).filter fun p => p ∈ rootTubes gs n

theorem guardBadPrimes_card (a : ℝ) (gs : List (ℝ × ℝ)) (n : ℕ)
    (hR : ∀ g ∈ gs, 0 ≤ g.2) :
    (guardBadPrimes a gs n).card ≤ (gs.map fun g => rootTubeBudget g.2).sum := by
  have hs : guardBadPrimes a gs n ⊆ rootTubes gs n := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  exact (Finset.card_le_card hs).trans (rootTubes_card gs n hR)

theorem mem_guardBadPrimes (a : ℝ) (gs : List (ℝ × ℝ)) (n p : ℕ) (hp : 0 < p) :
    p ∈ guardBadPrimes a gs n ↔ p ∈ primeWindow a n ∧
      ∃ g ∈ gs, |(p : ℝ) - (n : ℝ) * g.1| ≤ g.2 := by
  simp only [guardBadPrimes, Finset.mem_filter, rootTubes_mem_iff gs n p hp]

#print axioms guardBadPrimes_card
#print axioms mem_guardBadPrimes

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
