module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.GlobalJump

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set Metric

/-- A locally analytic density gives a local Cauchy continuation; no globally
analytic extension of the density is required. -/
theorem cauchy_jump {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀) {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (hmatch : ∀ᶠ s : ℝ in 𝓝 x, f₀ s = f (s : ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → cauchy f₀ z = F z) ∧
      (z.im < 0 → cauchy f₀ z + 2 * Real.pi * Complex.I * f z = F z) := by
  obtain ⟨L, s, hs, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have hn : s ∩ {y : ℂ | AnalyticAt ℂ f y} ∈ 𝓝 (x : ℂ) :=
    inter_mem hs hf.eventually_analyticAt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hmatch
  let R : ℝ := min r ρ
  have hR : 0 < R := lt_min hr hρ
  have hRr : R ≤ r := min_le_left _ _
  have hRρ : R ≤ ρ := min_le_right _ _
  have hfU : AnalyticOnNhd ℂ f (ball (x : ℂ) R) :=
    fun y hy => (hsub (ball_subset_ball hRr hy)).2
  have hLU : LipschitzOnWith L f (ball (x : ℂ) R) :=
    hLip.mono fun y hy => (hsub (ball_subset_ball hRr hy)).1
  have ha : x - R / 2 < x := by linarith
  have hb : x < x + R / 2 := by linarith
  have hab : ∀ t ∈ Icc (x - R / 2) (x + R / 2), (t : ℂ) ∈ ball (x : ℂ) R := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_lt.mpr
    constructor <;> linarith [ht.1, ht.2]
  have hlocal : ∀ t ∈ Icc (x - R / 2) (x + R / 2), f₀ t = f (t : ℂ) := by
    intro t ht
    apply hρsub
    rw [mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith [ht.1, ht.2]
  exact cauchy_jump_of_interval hf₀ isOpen_ball hfU hLU hab hlocal ha hb (mem_ball_self hR)

#print axioms cauchy_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
