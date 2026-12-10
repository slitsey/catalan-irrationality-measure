module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Defs
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Montel

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

/-- The matrix operator norm bounds every entry, hence bounds right multiplication of rows. -/
theorem norm_vecMul_le {m : ℕ} (v : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖v ᵥ* A‖ ≤ (m : ℝ) * ‖v‖ * ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖∑ k : Fin m, v k * A k j‖ ≤ _
  calc
    _ ≤ ∑ k : Fin m, ‖v k * A k j‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin m, ‖v‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v k)
        (Matrix.norm_apply_le_linfty_opNorm A k j) (norm_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * ‖v‖ * ‖A‖ := by simp; ring

/-- A bound on the smaller cover gives a uniform bound on every full chart. -/
theorem row_bound_on_charts {ι : Type} {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i)) (T : Transition c m)
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h)
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hbound : ∀ i, ∀ z ∈ V i, ‖h i z‖ ≤ R)
    (hQ : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T.Q i j z‖ ≤ D) :
    ∀ i, ∀ z ∈ c.U i, ‖h i z‖ ≤ (m : ℝ) * R * D := by
  intro i z hz
  obtain ⟨j, hj⟩ := hVc z
  have hjV := interior_subset hj
  have hjU := hVU j hjV
  rw [← hh.rel j i z ⟨hjU, hz⟩]
  exact (norm_vecMul_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hbound j z hjV) (by positivity))
      (hQ j i z ⟨hjU, hz⟩) (norm_nonneg _) (by positivity))

/-- Uniformly bounded rows on the smaller cover form a locally bounded family on every chart. -/
theorem rows_locallyBounded {ι : Type} {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i)) (T : ℕ → Transition c m)
    {a : ℕ → Fin m → ℂ} {h : ℕ → ι → ℂ → Fin m → ℂ}
    (hh : ∀ n, (T n).IsRow (a n) (h n))
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hbound : ∀ n i, ∀ z ∈ V i, ‖h n i z‖ ≤ R)
    (hQ : ∀ n i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T n).Q i j z‖ ≤ D) :
    ∀ i, LocallyBounded (fun n => h n i) (c.U i) := by
  intro i K hK _
  exact ⟨(m : ℝ) * R * D, fun n z hz =>
    row_bound_on_charts V hVU hVc (T n) (hh n) hR hD (hbound n) (hQ n) i z (hK hz)⟩

/-- Each row is bounded on a closed chart from continuity and a finite limit at infinity. -/
theorem bound_on_closed_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {V : Set ℂ} (hV : IsClosed V) (hf : ContinuousOn f V)
    {a : E} (ha : Tendsto f (cobounded ℂ) (𝓝 a)) :
    ∃ R : ℝ, ∀ z ∈ V, ‖f z‖ ≤ R := by
  have he : ∀ᶠ z in cobounded ℂ, ‖f z‖ < ‖a‖ + 1 :=
    ha.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp he
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).inter_right hV
    |>.exists_bound_of_continuousOn (hf.mono inter_subset_right)
  refine ⟨max C (‖a‖ + 1), fun z hz => ?_⟩
  by_cases hzR : ‖z‖ ≤ R
  · exact (hC z ⟨by simpa using hzR, hz⟩).trans (le_max_left _ _)
  · exact (hR (le_of_lt (lt_of_not_ge hzR))).le.trans (le_max_right _ _)

#print axioms row_bound_on_charts

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof
