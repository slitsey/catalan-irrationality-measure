module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Jump

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric

/-- Analyticity at a real point supplies a sufficiently short integration
interval and its Cauchy continuation. -/
theorem local_intervalCauchy_jump {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      ∀ z : ℂ, (0 < z.im → intervalCauchy f a b z = F z) ∧
        (z.im < 0 → intervalCauchy f a b z + 2 * Real.pi * Complex.I * f z = F z) := by
  obtain ⟨L, s, hs, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have hn : s ∩ {y : ℂ | AnalyticAt ℂ f y} ∈ 𝓝 (x : ℂ) :=
    inter_mem hs hf.eventually_analyticAt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hfU : AnalyticOnNhd ℂ f (ball (x : ℂ) r) := fun y hy => (hsub hy).2
  have hLU : LipschitzOnWith L f (ball (x : ℂ) r) := hLip.mono fun y hy => (hsub hy).1
  have ha : x - r / 2 < x := by linarith
  have hb : x < x + r / 2 := by linarith
  have hab : ∀ t ∈ Icc (x - r / 2) (x + r / 2), (t : ℂ) ∈ ball (x : ℂ) r := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_lt.mpr
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨F, hF, hrel⟩ := intervalCauchy_jump isOpen_ball hfU hLU hab ha hb (mem_ball_self hr)
  exact ⟨x - r / 2, x + r / 2, ha, hb, F, hF, hrel⟩

#print axioms local_intervalCauchy_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
