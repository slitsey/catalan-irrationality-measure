module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Sequence

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- A normalized row near a problem with uniqueness has infinity value bounded away from zero. -/
theorem local_normalized_lower {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i))
    (S : Transition c m) (B : ℝ)
    (hB : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖S.Q i j z‖ ≤ B)
    (h0 : ∀ g, S.IsRow 0 g → ∀ i, ∀ z ∈ c.U i, g i z = 0) :
    ∃ η > 0, ∃ δ > 0, ∀ T : Transition c m,
      (∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T.Q i j z - S.Q i j z‖ ≤ η) →
      ∀ a h, T.IsRow a h → (∀ i, ∀ z ∈ V i, ‖h i z‖ ≤ 1) →
        (∃ i z, z ∈ V i ∧ (1 / 2 : ℝ) < ‖h i z‖) → δ ≤ ‖a‖ := by
  classical
  by_contra hn
  push_neg at hn
  let e : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hepos : ∀ n, 0 < e n := fun n => by dsimp [e]; positivity
  have hele : ∀ n, e n ≤ 1 := fun n => by
    dsimp [e]
    exact inv_le_one_of_one_le₀ (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  have hezero : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hex : ∀ n, ∃ T : Transition c m,
      (∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T.Q i j z - S.Q i j z‖ ≤ e n) ∧
      ∃ a h, T.IsRow a h ∧ (∀ i, ∀ z ∈ V i, ‖h i z‖ ≤ 1) ∧
        (∃ i z, z ∈ V i ∧ (1 / 2 : ℝ) < ‖h i z‖) ∧ ‖a‖ < e n := by
    intro n
    exact hn (e n) (hepos n) (e n) (hepos n)
  choose T hT a h hh hbound hnear ha using hex
  have hQ : ∀ n i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T n).Q i j z‖ ≤ max 0 (B + 1) := by
    intro n i j z hz
    calc
      _ ≤ ‖(T n).Q i j z - S.Q i j z‖ + ‖S.Q i j z‖ := norm_le_norm_sub_add _ _
      _ ≤ e n + B := add_le_add (hT n i j z hz) (hB i j z hz)
      _ ≤ max 0 (B + 1) := by linarith [hele n, le_max_right 0 (B + 1)]
  have hconv : ∀ i j, ∀ z ∈ c.U i ∩ c.U j,
      Tendsto (fun n => (T n).Q i j z) atTop (𝓝 (S.Q i j z)) := by
    intro i j z hz
    apply tendsto_pi_nhds.mpr
    intro r
    apply tendsto_pi_nhds.mpr
    intro s
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) _ hezero
    intro n
    exact (Matrix.norm_apply_le_linfty_opNorm ((T n).Q i j z - S.Q i j z) r s).trans
      (hT n i j z hz)
  have hazero : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (ha n).le) hezero
  exact normalized_sequence_impossible V hV hVU hVc hVb hh (le_max_left _ _) hQ hconv h0
    hazero hbound hnear

/-- Near a fixed problem with uniqueness, every row is bounded by its infinity value. -/
theorem local_row_bound {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i))
    (S : Transition c m) (B : ℝ)
    (hB : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖S.Q i j z‖ ≤ B)
    (h0 : ∀ g, S.IsRow 0 g → ∀ i, ∀ z ∈ c.U i, g i z = 0) :
    ∃ η > 0, ∃ C > 0, ∀ T : Transition c m,
      (∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T.Q i j z - S.Q i j z‖ ≤ η) →
      ∀ a h, T.IsRow a h → ∀ i, ∀ z ∈ V i, ‖h i z‖ ≤ C * ‖a‖ := by
  classical
  obtain ⟨η, hη, δ, hδ, hlower⟩ := local_normalized_lower V hV hVU hVc hVb S B hB h0
  refine ⟨η, hη, δ⁻¹, inv_pos.mpr hδ, fun T hT a h hh i z hz => ?_⟩
  by_cases hne : ∃ j w, w ∈ c.U j ∧ h j w ≠ 0
  · obtain ⟨R, hR, hrow, hnorm, hnear⟩ := normalize_row V hV hVU hVc hVb hh hne
    have hl := hlower T hT _ _ hrow hnorm hnear
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hl
    have hrhs : δ * R ≤ ‖a‖ := by simpa [mul_comm] using (le_inv_mul_iff₀ hR).mp hl
    have hzbound := hnorm i z hz
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hzbound
    have hzR : ‖h i z‖ ≤ R := (inv_mul_le_one₀ hR).mp hzbound
    exact (le_inv_mul_iff₀ hδ).mpr (by nlinarith)
  · have hzero : h i z = 0 := by
      by_contra hzi
      exact hne ⟨i, z, hVU i hz, hzi⟩
    rw [hzero, norm_zero]
    positivity

/-- A row bound implies uniqueness on the full cover. -/
theorem zero_row_of_bound {ι : Type} {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i)) {T : Transition c m} {C : ℝ}
    (hbound : ∀ a h, T.IsRow a h → ∀ i, ∀ z ∈ V i, ‖h i z‖ ≤ C * ‖a‖)
    {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow 0 h) :
    ∀ i, ∀ z ∈ c.U i, h i z = 0 := by
  intro i z hz
  obtain ⟨j, hj⟩ := hVc z
  have hjV := interior_subset hj
  have hzero : h j z = 0 := norm_eq_zero.mp (le_antisymm
    (by simpa using hbound 0 h hh j z hjV) (norm_nonneg _))
  rw [← hh.rel j i z ⟨hVU j hjV, hz⟩, hzero]
  simp

#print axioms local_row_bound

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof


