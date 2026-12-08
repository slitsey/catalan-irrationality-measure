module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityError
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityTubes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

open Filter

/-- A frozen rescaled integer comparison, with its actual bounded endpoint displacement. -/
structure FrozenComparison where
  intercept : ℚ
  slope : ℚ
  offset : ℚ
  strict : Bool

noncomputable def FrozenComparison.leading (c : FrozenComparison) (n p : ℕ) : ℝ :=
  (c.intercept : ℝ) * n + (c.slope : ℝ) * p

def FrozenComparison.leadingHolds (c : FrozenComparison) (n p : ℕ) : Prop :=
  if c.strict then 0 < c.leading n p else 0 ≤ c.leading n p

def FrozenComparison.discreteHolds (c : FrozenComparison) (n p : ℕ) : Prop :=
  if c.strict then 0 < c.leading n p + c.offset else 0 ≤ c.leading n p + c.offset

def FrozenComparison.ZeroTie (c : FrozenComparison) : Prop :=
  c.intercept = 0 → c.slope = 0 →
    if c.strict then c.offset ≤ 0 else 0 ≤ c.offset

/-- A nonconstant frozen comparison needs at most its prescribed single guard-root tube.
Constant nonzero comparisons stabilize eventually; identically zero ones use their exact tie. -/
theorem FrozenComparison.eventually_stable (c : FrozenComparison) (htie : c.ZeroTie) :
    ∃ gs : List (ℝ × ℝ), (∀ g ∈ gs, 0 ≤ g.2) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p ∉ rootTubes gs n →
        (c.discreteHolds n p ↔ c.leadingHolds n p) := by
  classical
  by_cases hs : c.slope = 0
  · by_cases ha : c.intercept = 0
    · have ho := htie ha hs
      refine ⟨[], by simp, Eventually.of_forall ?_⟩
      intro n p _
      cases ht : c.strict
      · have hoq : 0 ≤ c.offset := by simpa [ht] using ho
        have hoR : (0 : ℝ) ≤ c.offset := Rat.cast_nonneg.mpr hoq
        simp [FrozenComparison.discreteHolds, FrozenComparison.leadingHolds,
          FrozenComparison.leading, ha, hs, ht, hoR]
      · have hoq : c.offset ≤ 0 := by simpa [ht] using ho
        have hoR : (c.offset : ℝ) ≤ 0 := by exact_mod_cast hoq
        simp [FrozenComparison.discreteHolds, FrozenComparison.leadingHolds,
          FrozenComparison.leading, ha, hs, ht, not_lt.mpr hoR]
    · have haR : (c.intercept : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
      obtain ⟨N, hN⟩ := exists_nat_gt (|(c.offset : ℝ)| / |(c.intercept : ℝ)|)
      have hN' : |(c.offset : ℝ)| < (N : ℝ) * |(c.intercept : ℝ)| :=
        (div_lt_iff₀ (abs_pos.mpr haR)).mp hN
      refine ⟨[], by simp, ?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      intro p _
      have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hm : |(c.offset : ℝ)| < |c.leading n p| := by
        simp only [FrozenComparison.leading, hs, Rat.cast_zero, zero_mul, add_zero, abs_mul]
        rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
        nlinarith [abs_nonneg (c.intercept : ℝ)]
      have hst := comparison_stable (e := (c.offset : ℝ)) (le_refl |(c.offset : ℝ)|) hm
      cases ht : c.strict
      · simpa [FrozenComparison.discreteHolds, FrozenComparison.leadingHolds, ht] using hst.2
      · simpa [FrozenComparison.discreteHolds, FrozenComparison.leadingHolds, ht] using hst.1
  · have hsR : (c.slope : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hs
    let ρ : ℝ := -(c.intercept : ℝ) / (c.slope : ℝ)
    let R : ℝ := |(c.offset : ℝ)| / |(c.slope : ℝ)|
    refine ⟨[(ρ, R)], ?_, Eventually.of_forall ?_⟩
    · intro g hg
      have hg' : g = (ρ, R) := List.mem_singleton.mp hg
      subst g
      exact div_nonneg (abs_nonneg _) (abs_nonneg _)
    · intro n p hp
      have hp' : p ∉ rootTube ρ R n := by simpa [rootTubes] using hp
      have hout : R < |(p : ℝ) - (n : ℝ) * ρ| :=
        lt_of_not_ge (fun h => hp' (mem_rootTube h))
      have hst := affine_comparison_stable (a := (c.intercept : ℝ)) (s := (c.slope : ℝ))
        (e := (c.offset : ℝ)) (N := (n : ℝ)) (p := (p : ℝ)) hsR
        (le_refl |(c.offset : ℝ)|) hout
      cases ht : c.strict
      · simpa [FrozenComparison.discreteHolds, FrozenComparison.leadingHolds,
          FrozenComparison.leading, ht] using hst.2
      · simpa [FrozenComparison.discreteHolds, FrozenComparison.leadingHolds,
          FrozenComparison.leading, ht] using hst.1

#print axioms FrozenComparison.eventually_stable

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
