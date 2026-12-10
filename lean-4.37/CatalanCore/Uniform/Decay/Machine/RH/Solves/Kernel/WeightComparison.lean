module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Metric

/-- Uniform continuity of a phase bounds nearby exponential weights with any positive rate loss. -/
theorem exponential_weight_comparison {U : Set ℂ} (hU : IsCompact U) {b : ℂ → ℝ}
    (hb : ContinuousOn b U) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ j : ℕ, ∀ ξ ∈ U, ∀ η ∈ U, ∀ w ∈ U,
      dist ξ η < R → dist w ξ < R →
      Real.exp (b w * j) ≤ Real.exp (ε * j) * Real.exp (b η * j) := by
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp (hU.uniformContinuousOn_of_continuous hb) ε hε
  refine ⟨d / 2, by positivity, ?_⟩
  intro j ξ hξ η hη w hw hξη hwξ
  have hwη : dist w η < d := lt_of_le_of_lt (dist_triangle w ξ η) (by linarith)
  have hphase := hdist w hw η hη hwη
  rw [Real.dist_eq] at hphase
  have hle : b w ≤ ε + b η := by linarith [le_abs_self (b w - b η)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

