module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.NormalizedReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
open ContourProof

theorem marked_reflected {P : Parameters} {C : Curve P} {z : ℂ} (hz : z ∈ marked C) : star z ∈ marked C := by
  simp only [marked, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z <;> simp

/-- A matching estimate on the upper face extends across a symmetric chart by reflection. -/
theorem CurveData.matching_of_upper {P : Parameters} {C : Curve P} {D : Lenses} {δ : ℝ}
    (X : CurveData C D) {U : Set ℂ} (hUX : U ⊆ X.domain)
    (hUsym : ∀ z ∈ U, star z ∈ U)
    (hreflect : ∀ z ∈ U, 0 < z.im → ∀ j : ℕ, 1 ≤ j → ∀ t k o,
      X.actualFrame j t k o (star z) * lensMatrix P D j t k o (star z) * (outer C j (star z))⁻¹ =
        entryConjugate (X.actualFrame j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹) * lowerCharacter (gapPhase C j))
    (hupper : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C → ∀ ε > (0 : ℝ),
      ∀ᶠ j : ℕ in atTop, ∀ t k : ℂ, ∀ o : Offset P, ∀ z ∈ K, 0 < z.im →
        ‖X.actualFrame j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹ -
          X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖normalizedFrame P C D X.actualFrame j t k o z -
          X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε := by
  let K' := K ∪ star '' K
  have hK' : IsCompact K' := hK.union (hK.image continuous_star)
  have hK'U : K' ⊆ U \ marked C := by
    intro z hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact hKU hz
    · exact ⟨hUsym w (hKU hw).1, fun hm => (hKU hw).2 (by simpa using marked_reflected hm)⟩
  filter_upwards [hupper K' hK' hK'U (ε/4) (by positivity), eventually_ge_atTop (1 : ℕ)] with j hj hj1
  intro t ht k hk o z hz him
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hzstar : star z ∈ K' := Or.inr ⟨z, hz, rfl⟩
    have hpos : 0 < (star z).im := by simpa [Complex.star_def] using neg_pos.mpr hneg
    have hF := hreflect (star z) (hK'U hzstar).1 hpos j hj1 t k o
    have hM := X.limiting_model_reflection (gapPhase C j) t o
      ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ (gapPhase_norm C j) (hUX (hK'U hzstar).1) hpos
    simp only [star_star] at hF hM
    dsimp only [normalizedFrame]
    rw [hF, hM, ← sub_mul, ← entryConjugate_sub]
    calc
      _ ≤ ‖entryConjugate (X.actualFrame j t k o (star z) * lensMatrix P D j t k o (star z) *
        (outer C j (star z))⁻¹ - X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ (star z))‖ *
          ‖lowerCharacter (gapPhase C j)‖ := norm_mul_le _ _
      _ ≤ (4 * ‖X.actualFrame j t k o (star z) * lensMatrix P D j t k o (star z) *
        (outer C j (star z))⁻¹ - X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ (star z)‖) * 1 :=
        mul_le_mul (entryConjugate_norm_le _) (lowerCharacter_norm_le (gapPhase_norm C j)) (norm_nonneg _) (by positivity)
      _ ≤ ε := by have hh := hj t k o (star z) hzstar hpos; nlinarith
  · exact (hj t k o z (Or.inl hz) hpos).trans (by linarith)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
