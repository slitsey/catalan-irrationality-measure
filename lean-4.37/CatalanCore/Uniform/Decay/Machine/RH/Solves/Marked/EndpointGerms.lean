module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Endpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PiecewiseLocal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open MeasureTheory Filter Topology Set Metric Beta

/-- Local analytic germs vanishing on both sides give a finite endpoint value.
The local interval selection is the one in Beta.tendsto_mul_cauchy_piecewise_of_germs. -/
theorem cauchy_vanishing_germ_limit {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {f₁ f₂ : ℂ → ℂ} {x : ℝ} (hf₁ : AnalyticAt ℂ f₁ (x : ℂ))
    (hf₂ : AnalyticAt ℂ f₂ (x : ℂ))
    (hmatch : ∀ᶠ s : ℝ in 𝓝 x,
      (s < x → f₀ s = f₁ (s : ℂ)) ∧ (x < s → f₀ s = f₂ (s : ℂ)))
    (hz₁ : f₁ x = 0) (hz₂ : f₂ x = 0) :
    ∃ v : ℂ, Tendsto (cauchy f₀)
      (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 v) := by
  obtain ⟨L₁, s₁, hs₁, hLip₁⟩ := hf₁.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨L₂, s₂, hs₂, hLip₂⟩ := hf₂.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhds_iff.mp (inter_mem hs₁ hf₁.eventually_analyticAt)
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (inter_mem hs₂ hf₂.eventually_analyticAt)
  obtain ⟨ρ, hρ, hsubρ⟩ := Metric.mem_nhds_iff.mp hmatch
  let R : ℝ := min (min r₁ r₂) ρ
  have hR : 0 < R := lt_min (lt_min hr₁ hr₂) hρ
  have hR₁ : R ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR₂ : R ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hRρ : R ≤ ρ := min_le_right _ _
  have hfU₁ : AnalyticOnNhd ℂ f₁ (ball (x : ℂ) r₁) := fun z hz => (hsub₁ hz).2
  have hfU₂ : AnalyticOnNhd ℂ f₂ (ball (x : ℂ) r₂) := fun z hz => (hsub₂ hz).2
  have hLU₁ : LipschitzOnWith L₁ f₁ (ball (x : ℂ) r₁) := hLip₁.mono (fun z hz => (hsub₁ hz).1)
  have hLU₂ : LipschitzOnWith L₂ f₂ (ball (x : ℂ) r₂) := hLip₂.mono (fun z hz => (hsub₂ hz).1)
  have hnear : ∀ s ∈ Icc (x - R / 2) (x + R / 2), |s - x| < R := by
    intro s hs
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcnear : ∀ s ∈ Icc (x - R / 2) (x + R / 2), (s : ℂ) ∈ ball (x : ℂ) R := by
    intro s hs
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hnear s hs
  apply cauchy_piecewise_vanishing_limit hf₀ isOpen_ball isOpen_ball hfU₁ hfU₂ hLU₁ hLU₂
    (by linarith : x - R / 2 < x) (by linarith : x < x + R / 2)
  · intro s hs
    exact ball_subset_ball hR₁ (hcnear s ⟨hs.1, by linarith [hs.2]⟩)
  · intro s hs
    exact ball_subset_ball hR₂ (hcnear s ⟨by linarith [hs.1], hs.2⟩)
  · intro s hs
    apply (hsubρ ?_).1 hs.2
    rw [mem_ball, Real.dist_eq]
    exact (hnear s ⟨hs.1.le, by linarith [hs.2]⟩).trans_le hRρ
  · intro s hs
    apply (hsubρ ?_).2 hs.1
    rw [mem_ball, Real.dist_eq]
    exact (hnear s ⟨by linarith [hs.1], hs.2.le⟩).trans_le hRρ

  · exact hz₁
  · exact hz₂

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
