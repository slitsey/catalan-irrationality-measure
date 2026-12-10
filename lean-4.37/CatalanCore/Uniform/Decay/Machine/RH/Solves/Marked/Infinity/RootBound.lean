module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Root

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology

theorem exists_inverseRoot_bound : ∃ r > (0 : ℝ), ∃ K : ℝ, 1 ≤ K ∧ ∀ w, ‖w‖ ≤ r →
    AnalyticAt ℂ inverseRoot w ∧ inverseRoot w ≠ 0 ∧ 1 + inverseRoot w ≠ 0 ∧
    ‖(inverseRoot w)⁻¹‖ ≤ K ∧ ‖1 + inverseRoot w‖ ≤ K ∧ ‖(1 + inverseRoot w)⁻¹‖ ≤ K ∧
    (w ≠ 0 → Beta.sq w⁻¹ = w⁻¹ * inverseRoot w) := by
  obtain ⟨r0, hr0, hq, hs⟩ := exists_inverseRoot_disc
  let r : ℝ := r0 / 2
  have hr : 0 < r := half_pos hr0
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) r0 := by
    intro w hw
    have hn : ‖w‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hw
    simp only [mem_ball, dist_zero_right]
    dsimp [r] at hn
    linarith
  have hc1 : ContinuousOn (fun w => (inverseRoot w)⁻¹) (closedBall (0 : ℂ) r) := by
    intro w hw
    exact ((hq w (hsub hw)).1.inv (hq w (hsub hw)).2.1).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun w => 1 + inverseRoot w) (closedBall (0 : ℂ) r) := by
    intro w hw
    exact (analyticAt_const.add (hq w (hsub hw)).1).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn (fun w => (1 + inverseRoot w)⁻¹) (closedBall (0 : ℂ) r) := by
    intro w hw
    exact ((analyticAt_const.add (hq w (hsub hw)).1).inv
      (hq w (hsub hw)).2.2).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc2
  obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc3
  let K : ℝ := 1 + max A 0 + max B 0 + max E 0
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [le_max_right A 0, le_max_right B 0, le_max_right E 0]
  have hAK : A ≤ K := by dsimp [K]; linarith [le_max_left A 0, le_max_right B 0, le_max_right E 0]
  have hBK : B ≤ K := by dsimp [K]; linarith [le_max_right A 0, le_max_left B 0, le_max_right E 0]
  have hEK : E ≤ K := by dsimp [K]; linarith [le_max_right A 0, le_max_right B 0, le_max_left E 0]
  refine ⟨r, hr, K, hK, ?_⟩
  intro w hw
  have hwB : w ∈ closedBall (0 : ℂ) r := by simpa only [mem_closedBall, dist_zero_right] using hw
  exact ⟨(hq w (hsub hwB)).1, (hq w (hsub hwB)).2.1, (hq w (hsub hwB)).2.2,
    (hA w hwB).trans hAK, (hB w hwB).trans hBK, (hE w hwB).trans hEK, hs w (hsub hwB)⟩

#print axioms exists_inverseRoot_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
