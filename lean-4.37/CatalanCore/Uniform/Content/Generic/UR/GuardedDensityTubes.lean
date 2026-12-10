module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
public import Mathlib.Data.Int.Interval

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-- Integer points within a fixed radius of the dilated guard root. -/
noncomputable def rootTube (ρ R : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈(n : ℝ) * ρ - R⌉ ⌊(n : ℝ) * ρ + R⌋).image Int.toNat

noncomputable def rootTubeBudget (R : ℝ) : ℕ := 2 * (⌈R⌉ : ℤ).toNat + 1

theorem mem_rootTube {ρ R : ℝ} {n p : ℕ}
    (h : |(p : ℝ) - (n : ℝ) * ρ| ≤ R) : p ∈ rootTube ρ R n := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  have hl' : (n : ℝ) * ρ - R ≤ ((p : ℤ) : ℝ) := by
    push_cast
    linarith
  have hu' : ((p : ℤ) : ℝ) ≤ (n : ℝ) * ρ + R := by
    push_cast
    linarith
  apply Finset.mem_image.mpr
  refine ⟨(p : ℤ), Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl', Int.le_floor.mpr hu'⟩, ?_⟩
  exact Int.toNat_natCast p

theorem rootTube_card (ρ R : ℝ) (n : ℕ) (hR : 0 ≤ R) :
    (rootTube ρ R n).card ≤ rootTubeBudget R := by
  have hceilR : (0 : ℤ) ≤ ⌈R⌉ := by
    exact_mod_cast (hR.trans (Int.le_ceil R))
  have hspan : (⌊(n : ℝ) * ρ + R⌋ : ℤ) + 1 - ⌈(n : ℝ) * ρ - R⌉ ≤
      2 * ⌈R⌉ + 1 := by
    have hl := Int.le_ceil ((n : ℝ) * ρ - R)
    have hu := Int.floor_le ((n : ℝ) * ρ + R)
    have hr := Int.le_ceil R
    exact_mod_cast (show
      ((⌊(n : ℝ) * ρ + R⌋ : ℤ) : ℝ) + 1 -
          ((⌈(n : ℝ) * ρ - R⌉ : ℤ) : ℝ) ≤ 2 * ((⌈R⌉ : ℤ) : ℝ) + 1 by
      linarith)
  calc
    (rootTube ρ R n).card ≤
        (Finset.Icc ⌈(n : ℝ) * ρ - R⌉ ⌊(n : ℝ) * ρ + R⌋).card :=
      Finset.card_image_le
    _ = ((⌊(n : ℝ) * ρ + R⌋ : ℤ) + 1 - ⌈(n : ℝ) * ρ - R⌉).toNat :=
      Int.card_Icc _ _
    _ ≤ rootTubeBudget R := by
      unfold rootTubeBudget
      omega

/-- Finite unions preserve the explicit sum of the per-root budgets. -/
noncomputable def rootTubes (gs : List (ℝ × ℝ)) (n : ℕ) : Finset ℕ :=
  gs.foldr (fun g acc => rootTube g.1 g.2 n ∪ acc) ∅

theorem rootTubes_card (gs : List (ℝ × ℝ)) (n : ℕ)
    (hR : ∀ g ∈ gs, 0 ≤ g.2) :
    (rootTubes gs n).card ≤ (gs.map fun g => rootTubeBudget g.2).sum := by
  induction gs with
  | nil => simp [rootTubes]
  | cons g gs ih =>
      have hg := hR g (by simp)
      have hgs := ih (fun r hr => hR r (by simp [hr]))
      exact (Finset.card_union_le _ _).trans
        (by simpa [rootTubes] using add_le_add (rootTube_card g.1 g.2 n hg) hgs)

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
