module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!# The arc ODE, abstractly (df04-bind, arc redesign)

A `C¹` vector field bounded by `M` on a closed ball `B(x₀, a)` has, from every start point in `B(x₀, r)`,
a solution on `[0, L]` which stays in `B(x₀, a)`, provided `r + M L < a`. This is the only analytic content
of the arc check: the check computes `M` by ball evaluation and the condition `r + M L < a` is a rational
inequality.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Metric Set Filter Topology

section ArcODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution on `[0, L]` whose derivative has norm at most `M` while inside `B(x₀, a)` moves at speed
at most `M`, hence stays inside, when `r + M L < a`. -/
theorem solution_speed_bound {G : E → E} {α : ℝ → E} {x₀ : E} {a r M L : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ u ∈ closedBall x₀ a, ‖G u‖ ≤ M)
    (hα : ∀ t ∈ Icc (0 : ℝ) L, HasDerivWithinAt α (G (α t)) (Icc 0 L) t)
    (h0 : dist (α 0) x₀ ≤ r) (hr : r + M * L < a) :
    ∀ t ∈ Icc (0 : ℝ) L, ‖α t - α 0‖ ≤ M * t := by
  have hcont : ContinuousOn α (Icc 0 L) := fun t ht => (hα t ht).continuousWithinAt
  let s : Set ℝ := {t | ‖α t - α 0‖ ≤ M * t}
  have hsub : Icc (0 : ℝ) L ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have h1 : IsClosed {t ∈ Icc (0 : ℝ) L | M * t - ‖α t - α 0‖ ∈ Ici (0 : ℝ)} :=
        ContinuousOn.preimage_isClosed_of_isClosed
          (f := fun t => (M * t - ‖α t - α 0‖)) (s := Icc (0 : ℝ) L)
          ((continuousOn_const.mul continuousOn_id).sub ((hcont.sub continuousOn_const).norm))
          isClosed_Icc isClosed_Ici
      convert h1 using 1
      ext t
      simp only [s, mem_inter_iff, mem_setOf_eq, mem_Ici, sub_nonneg]
      tauto
    · simp [s]
    · rintro t ⟨ht, ht0, htL⟩
      have hts : ‖α t - α 0‖ ≤ M * t := ht
      have hML : M * t ≤ M * L := mul_le_mul_of_nonneg_left htL.le hM
      have hdist : dist (α t) x₀ ≤ r + M * L := by
        calc dist (α t) x₀ ≤ dist (α t) (α 0) + dist (α 0) x₀ := dist_triangle _ _ _
          _ ≤ M * t + r := by rw [dist_eq_norm]; linarith
          _ ≤ r + M * L := by linarith
      set δ : ℝ := a - (r + M * L) with hδ
      have hδpos : 0 < δ := by linarith
      obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.mp (hcont t ⟨ht0, htL.le⟩) δ hδpos
      have hb : t < min (t + η) L := lt_min (by linarith) htL
      refine mem_of_superset (Ioo_mem_nhdsGT hb) ?_
      intro y hy
      have hy1 : y < t + η := lt_of_lt_of_le hy.2 (min_le_left _ _)
      have hy2 : y < L := lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hsub' : Icc t y ⊆ Icc 0 L := fun τ hτ => ⟨ht0.trans hτ.1, hτ.2.trans hy2.le⟩
      have hin : ∀ τ ∈ Icc t y, α τ ∈ closedBall x₀ a := by
        intro τ hτ
        have hτ' : dist (α τ) (α t) < δ := by
          refine hηc (hsub' hτ) ?_
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
        rw [mem_closedBall]
        calc dist (α τ) x₀ ≤ dist (α τ) (α t) + dist (α t) x₀ := dist_triangle _ _ _
          _ ≤ a := by linarith
      have hmv : ‖α y - α t‖ ≤ M * ‖y - t‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := α) (f' := fun τ => G (α τ))
          (s := Icc t y) (fun τ hτ => (hα τ (hsub' hτ)).mono hsub')
          (fun τ hτ => hbd _ (hin τ hτ)) (convex_Icc t y) (left_mem_Icc.mpr hy.1.le)
          (right_mem_Icc.mpr hy.1.le)
      show ‖α y - α 0‖ ≤ M * y
      rw [Real.norm_of_nonneg (by linarith [hy.1] : 0 ≤ y - t)] at hmv
      calc ‖α y - α 0‖ = ‖(α y - α t) + (α t - α 0)‖ := by congr 1; abel
        _ ≤ ‖α y - α t‖ + ‖α t - α 0‖ := norm_add_le _ _
        _ ≤ M * (y - t) + M * t := by linarith
        _ = M * y := by ring
  exact fun t ht => hsub ht

variable [CompleteSpace E] [ProperSpace E]

/-- Picard-Lindelöf on `[0, L]` for a `C¹` field on a closed ball, with the tube estimate. -/
theorem arc_ode_exists {G : E → E} {x₀ u : E} {a r M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hr0 : 0 ≤ r)
    (hG : ContDiffOn ℝ 1 G (closedBall x₀ a))
    (hbd : ∀ v ∈ closedBall x₀ a, ‖G v‖ ≤ M) (hu : dist u x₀ ≤ r) (hr : r + M * L < a) :
    ∃ γ : ℝ → E, γ 0 = u ∧ ∀ t ∈ Icc (0 : ℝ) L,
      ‖γ t - u‖ ≤ M * t ∧ γ t ∈ closedBall x₀ a ∧ HasDerivWithinAt γ (G (γ t)) (Icc 0 L) t := by
  obtain ⟨K, hK⟩ := hG.exists_lipschitzOnWith one_ne_zero (convex_closedBall x₀ a) (isCompact_closedBall x₀ a)
  have ha : 0 ≤ a := by nlinarith
  have hpl : IsPicardLindelof (fun _ : ℝ => G) (tmin := 0) (tmax := L) ⟨0, left_mem_Icc.mpr hL⟩ x₀
      ⟨a, ha⟩ ⟨r, hr0⟩ ⟨M, hM⟩ K := by
    refine IsPicardLindelof.of_time_independent (fun v hv => hbd v hv) hK ?_
    show M * max (L - 0) (0 - 0) ≤ a - r
    rw [max_eq_left (by linarith)]; linarith
  have hu' : u ∈ closedBall x₀ (⟨r, hr0⟩ : NNReal) := by simpa using hu
  obtain ⟨γ, hγ0, hγ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hu'
  have hγ0' : γ 0 = u := hγ0
  have hd : ∀ t ∈ Icc (0 : ℝ) L, HasDerivWithinAt γ (G (γ t)) (Icc 0 L) t := hγ
  have hsp := solution_speed_bound hM hbd hd (by rw [hγ0']; exact hu) hr
  refine ⟨γ, hγ0', fun t ht => ⟨by rw [← hγ0']; exact hsp t ht, ?_, hd t ht⟩⟩
  rw [mem_closedBall]
  have h1 : ‖γ t - γ 0‖ ≤ M * t := hsp t ht
  calc dist (γ t) x₀ ≤ dist (γ t) (γ 0) + dist (γ 0) x₀ := dist_triangle _ _ _
    _ ≤ M * t + r := by rw [dist_eq_norm]; rw [hγ0'] at h1 ⊢; linarith
    _ ≤ a := by nlinarith [ht.2]

end ArcODE

end CatalanCore.Uniform.Decay.Machine
