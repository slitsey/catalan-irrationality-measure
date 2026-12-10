module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Subharmonic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open InnerProductSpace MeasureTheory Metric Set Filter Topology

/-- The norm of a complex analytic function is subharmonic. -/
theorem analyticOnNhd_norm_subharmonicOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ → F} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) : SubharmonicOn (fun z => ‖f z‖) U := by
  refine ⟨hf.continuousOn.norm, fun x hx => ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨ℓ, hℓnorm, hℓx⟩ := exists_dual_vector'' ℝ (f x)
  have hg : HarmonicOnNhd (ℓ ∘ f) U := fun z hz => (hf z hz).harmonicAt.comp_CLM ℓ
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  have hgi : IntegrableOn (ℓ ∘ f) (ball x r) :=
    ((hg.continuousOn.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hni : IntegrableOn (fun z => ‖f z‖) (ball x r) :=
    ((hf.continuousOn.norm.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hle : ∫ y in ball x r, ℓ (f y) ≤ ∫ y in ball x r, ‖f y‖ := by
    apply integral_mono_ae hgi hni
    filter_upwards with y
    calc
      ℓ (f y) ≤ ‖ℓ (f y)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖f y‖ := ℓ.le_opNorm _
      _ ≤ ‖f y‖ := mul_le_of_le_one_left (norm_nonneg _) hℓnorm
  have hmean : (⨍ y in ball x r, ℓ (f y)) = ‖f x‖ :=
    ((hg.mono hrU).setAverage_ball_eq hr.1).trans hℓx
  rw [← hmean, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- A function locally equal to the norm of an analytic function is subharmonic. -/
theorem subharmonicOn_of_locally_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ f : ℂ → F, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, u y = ‖f y‖) :
    SubharmonicOn u U := by
  apply subharmonicOn_of_locally_subharmonicOn
  intro x hx
  obtain ⟨f, hf, hfu⟩ := h x hx
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (hf.eventually_analyticAt.and hfu)
  refine ⟨V, hVo, hxV, ?_⟩
  have hfv : AnalyticOnNhd ℂ f (U ∩ V) := fun y hy => (hV hy.2).1
  exact (analyticOnNhd_norm_subharmonicOn hfv (hU.inter hVo)).congr
    (hU.inter hVo) (fun y hy => (hV hy.2).2)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero


