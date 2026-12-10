module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Set Metric

theorem dense_nonreal : Dense {z : ℂ | z.im ≠ 0} := by
  rw [Metric.dense_iff]
  intro z ε hε
  by_cases hz : z.im ≠ 0
  · exact ⟨z, mem_ball_self hε, hz⟩
  · have him : z.im = 0 := not_ne_iff.mp hz
    refine ⟨z + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · simpa [him] using (ne_of_gt (half_pos hε))

/-- Local analytic germs agreeing away from the real line have one canonical analytic extension. -/
theorem analytic_extend_off_real {U : Set ℂ} (f : ℂ → ℂ)
    (h : ∀ x ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → f z = g z) :
    ∀ x ∈ U, AnalyticAt ℂ (extendFrom {z : ℂ | z.im ≠ 0} f) x := by
  intro x hx
  obtain ⟨g, hg, he⟩ := h x hx
  have heq : extendFrom {z : ℂ | z.im ≠ 0} f =ᶠ[𝓝 x] g := by
    filter_upwards [hg.eventually_continuousAt, he.eventually_nhds] with y hgy hey
    apply extendFrom_eq (dense_nonreal y)
    apply Filter.Tendsto.congr' _ hgy.continuousWithinAt.tendsto
    filter_upwards [hey.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz him
    exact (hz him).symm
  exact hg.congr heq.symm

#print axioms dense_nonreal
#print axioms analytic_extend_off_real

end CatalanCore.Uniform.Decay.Machine.RH.Solves
