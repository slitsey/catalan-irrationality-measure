module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Gauge

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

theorem exists_inverseGauge_bound {P : Parameters} (C : Curve P) :
    ∃ r > (0 : ℝ), ∃ M : ℝ, 1 ≤ M ∧ ∀ j a w, ‖w‖ ≤ r →
      AnalyticAt ℂ (inverseGauge C j a) w ∧
      ‖inverseGauge C j a w‖ ≤ M ^ j ∧ ‖(inverseGauge C j a w)⁻¹‖ ≤ M ^ j := by
  obtain ⟨r0, hr0, hG⟩ := exists_inverseGauge_disc C
  let r : ℝ := r0 / 2
  have hr : 0 < r := half_pos hr0
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) r0 := by
    intro w hw
    have hn : ‖w‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hw
    simp only [mem_ball, dist_zero_right]
    dsimp [r] at hn
    linarith
  have hc (a : Fin 4) : ContinuousOn (inverseGauge C 1 a) (closedBall (0 : ℂ) r) :=
    ((hG 1 a).continuousOn).mono hsub
  have hd (a : Fin 4) : ContinuousOn (fun w => (inverseGauge C 1 a w)⁻¹) (closedBall (0 : ℂ) r) := by
    intro w hw
    exact (((hG 1 a) w (hsub hw)).inv (inverseGauge_ne_zero C 1 a w)).continuousAt.continuousWithinAt
  choose A hA using (fun a : Fin 4 => (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hc a))
  choose B hB using (fun a : Fin 4 => (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hd a))
  let M : ℝ := 1 + ∑ a : Fin 4, (max (A a) 0 + max (B a) 0)
  have hM : 1 ≤ M := by
    have hs : 0 ≤ ∑ a : Fin 4, (max (A a) 0 + max (B a) 0) := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp [M]
    linarith
  have hcoef (a : Fin 4) : A a ≤ M ∧ B a ≤ M := by
    have hs : max (A a) 0 + max (B a) 0 ≤ ∑ b : Fin 4, (max (A b) 0 + max (B b) 0) :=
      Finset.single_le_sum (f := fun b : Fin 4 => max (A b) 0 + max (B b) 0)
        (fun _ _ => by positivity) (Finset.mem_univ a)
    constructor
    · dsimp [M]
      linarith [le_max_left (A a) 0, le_max_right (B a) 0]
    · dsimp [M]
      linarith [le_max_left (B a) 0, le_max_right (A a) 0]
  refine ⟨r, hr, M, hM, ?_⟩
  intro j a w hw
  have hwB : w ∈ closedBall (0 : ℂ) r := by simpa only [mem_closedBall, dist_zero_right] using hw
  have hwa := (hG j a) w (hsub hwB)
  refine ⟨hwa, ?_, ?_⟩
  · rw [inverseGauge_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hA a w hwB).trans (hcoef a).1) _
  · rw [inverseGauge_pow, ← inv_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hB a w hwB).trans (hcoef a).2) _

#print axioms exists_inverseGauge_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
