module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Certificate

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

 theorem small_start_radius {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (z : ℂ) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
      norm1C ((polyVal (derivY A.P) x (1 / 2) z)⁻¹) *
        realDev (derivY A.P) (x, 0) 1 (norm1C z) (5 * ρ) < 1 / 32 := by
  let F : ℝ → ℝ := fun ρ => norm1C ((polyVal (derivY A.P) x (1 / 2) z)⁻¹) *
    realDev (derivY A.P) (x, 0) 1 (norm1C z) (5 * ρ)
  have hF : Continuous F := by
    have h1 : Continuous (fun ρ : ℝ => ((fun k => |x k|), ((1 : ℝ), norm1C z + 5 * ρ))) := by fun_prop
    have h0 : Continuous (fun _ : ℝ => absVal (derivY A.P) (fun k => |x k|) 1 (norm1C z)) := continuous_const
    have he : F = (fun ρ : ℝ => norm1C ((polyVal (derivY A.P) x (1 / 2) z)⁻¹) *
        (absVal (derivY A.P) (fun k => |x k|) 1 (norm1C z + 5 * ρ) -
          absVal (derivY A.P) (fun k => |x k|) 1 (norm1C z))) := by
      funext ρ
      simp [F, realDev]
    rw [he]
    exact continuous_const.mul (((absVal_continuous (derivY A.P)).comp h1).sub h0)
  have hF0 : F 0 = 0 := by simp [F, realDev]
  have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), F ρ < 1 / 32 :=
    hF.continuousAt.eventually_lt continuousAt_const (by rw [hF0]; norm_num)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ / 2, by positivity, ?_⟩
  intro ρ hρ hρδ
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ]
  linarith

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
