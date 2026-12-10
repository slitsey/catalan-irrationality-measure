module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.IntervalEndpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PiecewiseCauchy

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology MeasureTheory Set

/-- A vanishing analytic density removes the logarithmic endpoint divergence. -/
theorem intervalCauchy_vanishing_limit {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {a b : ℝ} (hle : a ≤ b) (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    {x : ℂ} (hx : x ∈ U) (hfx : f x = 0) :
    Tendsto (Beta.intervalCauchy f a b)
      (𝓝 x ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (∫ t in Icc a b, dslope f (t : ℂ) x)) := by
  let R : ℂ → ℂ := fun z => ∫ t in Icc a b, dslope f (t : ℂ) z
  have hR : ContinuousAt R x :=
    ((Beta.differentiableOn_integral_dslope hU hf hL hab).differentiableAt (hU.mem_nhds hx)).continuousAt
  have hq : ContinuousAt (dslope f x) x := continuousAt_dslope_same.mpr (hf x hx).differentiableAt
  have htlog : Tendsto (fun z : ℂ => dslope f x z *
      ((z - x) * Complex.log ((b : ℂ) - z) - (z - x) * Complex.log ((a : ℂ) - z)))
      (𝓝 x) (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using hq.tendsto.mul
      ((Beta.tendsto_sub_mul_log x b).sub (Beta.tendsto_sub_mul_log x a))
  have ht : Tendsto (fun z : ℂ => R z + dslope f x z *
      ((z - x) * Complex.log ((b : ℂ) - z) - (z - x) * Complex.log ((a : ℂ) - z)))
      (𝓝 x) (𝓝 (R x)) := by simpa only [add_zero] using hR.tendsto.add htlog
  apply (ht.mono_left inf_le_left).congr'
  have him : ∀ᶠ z : ℂ in (𝓝 x ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [Beta.intervalCauchy_decomposition hf hle hab hz, Beta.integral_real_sub_inv a b hz]
  have hfactor : f z = (z - x) * dslope f x z := by
    simpa only [smul_eq_mul] using (sub_smul_dslope_of_zero hfx z).symm
  rw [hfactor]
  dsimp only [R]
  ring

/-- A piecewise analytic density that vanishes on both sides has a finite Cauchy endpoint value. -/
theorem cauchy_piecewise_vanishing_limit {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {f₁ f₂ : ℂ → ℂ} {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : AnalyticOnNhd ℂ f₁ U₁) (hf₂ : AnalyticOnNhd ℂ f₂ U₂)
    {L₁ L₂ : NNReal} (hL₁ : LipschitzOnWith L₁ f₁ U₁) (hL₂ : LipschitzOnWith L₂ f₂ U₂)
    {a x b : ℝ} (ha : a < x) (hb : x < b)
    (hab₁ : ∀ t ∈ Icc a x, (t : ℂ) ∈ U₁) (hab₂ : ∀ t ∈ Icc x b, (t : ℂ) ∈ U₂)
    (h₁ : ∀ t ∈ Ioo a x, f₀ t = f₁ (t : ℂ))
    (h₂ : ∀ t ∈ Ioo x b, f₀ t = f₂ (t : ℂ))
    (hz₁ : f₁ x = 0) (hz₂ : f₂ x = 0) :
    ∃ v : ℂ, Tendsto (Beta.cauchy f₀)
      (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 v) := by
  have ht₁ := intervalCauchy_vanishing_limit hU₁ hf₁ hL₁ ha.le hab₁ (hab₁ x ⟨ha.le, le_rfl⟩) hz₁
  have ht₂ := intervalCauchy_vanishing_limit hU₂ hf₂ hL₂ hb.le hab₂ (hab₂ x ⟨le_rfl, hb.le⟩) hz₂
  have htR := (Beta.analyticAt_cauchy_compl_interval hf₀ ha hb).continuousAt.tendsto.mono_left
    (inf_le_left : 𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ 𝓝 (x : ℂ))
  refine ⟨_, ((ht₁.add ht₂).add htR).congr' ?_⟩
  have him : ∀ᶠ z : ℂ in (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  exact (Beta.cauchy_piecewise_decomposition hf₀ ha hb h₁ h₂ hz).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
