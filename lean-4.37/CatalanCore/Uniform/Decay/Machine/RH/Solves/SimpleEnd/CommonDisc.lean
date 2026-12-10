module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Metric

theorem finite_analytic_ball {ι : Type*} [Finite ι] {f : ι → ℂ → ℂ} {e : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) e) :
    ∃ r > (0 : ℝ), ∀ i, AnalyticOnNhd ℂ (f i) (ball e r) := by
  have he : ∀ᶠ z in 𝓝 e, ∀ i, AnalyticAt ℂ (f i) z := by
    rw [Filter.eventually_all]
    exact fun i => (hf i).eventually_analyticAt
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun i z hz => hsub hz i⟩

theorem finite_nonzero_ball {ι : Type*} [Finite ι] {f : ι → ℂ → ℂ} {e : ℂ}
    (hf : ∀ i, ContinuousAt (f i) e) (h0 : ∀ i, f i e ≠ 0) :
    ∃ r > (0 : ℝ), ∀ i z, z ∈ ball e r → f i z ≠ 0 := by
  have he : ∀ᶠ z in 𝓝 e, ∀ i, f i z ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun i => (hf i).eventually_ne (h0 i)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun i z hz => hsub hz i⟩

theorem finite_analytic_nonzero_ball {ι : Type*} [Finite ι] {f : ι → ℂ → ℂ} {e : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) e) (h0 : ∀ i, f i e ≠ 0) :
    ∃ r > (0 : ℝ), (∀ i, AnalyticOnNhd ℂ (f i) (ball e r)) ∧
      ∀ i z, z ∈ ball e r → f i z ≠ 0 := by
  obtain ⟨r,hr,ha⟩ := finite_analytic_ball hf
  obtain ⟨s,hs,hn⟩ := finite_nonzero_ball (fun i => (hf i).continuousAt) h0
  refine ⟨min r s, lt_min hr hs, ?_, ?_⟩
  · exact fun i z hz => ha i z (ball_subset_ball (min_le_left _ _) hz)
  · exact fun i z hz => hn i z (ball_subset_ball (min_le_right _ _) hz)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
