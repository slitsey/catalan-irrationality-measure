module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneLogs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LogEndpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootEndpoints

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology
open scoped Matrix.Norms.Operator

theorem analytic_zero_mul_factor {f L : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hf0 : f a = 0) (hL : Tendsto (fun z => (z - a) * L z) (𝓝 a) (𝓝 0)) :
    Tendsto (fun z => f z * L z) (𝓝 a) (𝓝 0) := by
  have hd : ContinuousAt (dslope f a) a := continuousAt_dslope_same.mpr hf.differentiableAt
  have ht := hL.mul hd.tendsto
  simp only [zero_mul] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro z
  have he : (z - a) * dslope f a z = f z := by
    simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hf0 z
  change ((z - a) * L z) * dslope f a z = f z * L z
  rw [← he]
  ring

theorem analytic_zeros_product_factor_sq {f g L : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hf0 : f a = 0) (hg0 : g a = 0)
    (hL : Tendsto (fun z => (z - a) * L z) (𝓝 a) (𝓝 0)) :
    Tendsto (fun z => f z * g z * (L z) ^ 2) (𝓝 a) (𝓝 0) := by
  have ht := (analytic_zero_mul_factor hf hf0 hL).mul (analytic_zero_mul_factor hg hg0 hL)
  simp only [mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by ring)

theorem tendsto_cutSq_one : Tendsto Beta.cutSq (𝓝 (1 : ℂ)) (𝓝 0) := by
  have hn (z : ℂ) : ‖Beta.cutSq z‖ = ‖Beta.sq z‖ := by
    have h1 := congrArg norm (Beta.cutSq_squared z)
    have h2 := congrArg norm (Beta.sq_squared z)
    rw [norm_pow] at h1 h2
    nlinarith [norm_nonneg (Beta.cutSq z), norm_nonneg (Beta.sq z)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [hn, norm_zero] using (Beta.tendsto_sq_endpoint (by norm_num : (1 : ℂ) ^ 2 = 1)).norm

theorem oneLogFrame_tendsto {A B C D f : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 1) (hB : AnalyticAt ℂ B 1) (hC : AnalyticAt ℂ C 1)
    (hD : AnalyticAt ℂ D 1) (hf : AnalyticAt ℂ f 1)
    (hA0 : A 1 = 0) (hC0 : C 1 = 0) (hf0 : f 1 = 0) :
    Tendsto (fun z => oneLogFrame (A z) (B z) (C z) (D z) (f z)
      (Complex.log (z - 1)) (Complex.log (1 - z)) (Beta.sq z) (Beta.cutSq z)) (𝓝 (1 : ℂ)) (𝓝 1) ∧
    Tendsto (fun z => (oneLogFrame (A z) (B z) (C z) (D z) (f z)
      (Complex.log (z - 1)) (Complex.log (1 - z)) (Beta.sq z) (Beta.cutSq z))⁻¹) (𝓝 (1 : ℂ)) (𝓝 1) := by
  have hLp : Tendsto (fun z : ℂ => (z - 1) * Complex.log (z - 1)) (𝓝 1) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => z - 1) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_id.sub_const (1 : ℂ) : Tendsto (fun z : ℂ => z - 1) (𝓝 1) (𝓝 (1 - 1)))
    exact Beta.tendsto_mul_log_zero.comp ht
  have hLm := Beta.tendsto_sub_mul_log (1 : ℂ) (1 : ℂ)
  have hs := Beta.tendsto_sq_endpoint (by norm_num : (1 : ℂ) ^ 2 = 1)
  have ha : Tendsto (fun z => -A z * Complex.log (1 - z) / oneLogDen + B z * Beta.cutSq z / 2) (𝓝 1) (𝓝 0) := by
    have ht := ((analytic_zero_mul_factor hA hA0 hLm).neg.div_const oneLogDen).add
      ((hB.continuousAt.tendsto.mul tendsto_cutSq_one).div_const 2)
    simpa using ht
  have hb : Tendsto (fun z => -C z * Complex.log (1 - z) / oneLogDen + D z * Beta.cutSq z / 2) (𝓝 1) (𝓝 0) := by
    have ht := ((analytic_zero_mul_factor hC hC0 hLm).neg.div_const oneLogDen).add
      ((hD.continuousAt.tendsto.mul tendsto_cutSq_one).div_const 2)
    simpa using ht
  have hc : Tendsto (fun z => f z * Complex.log (z - 1) / oneLogDen) (𝓝 1) (𝓝 0) := by
    simpa using (analytic_zero_mul_factor hf hf0 hLp).div_const oneLogDen
  have hd : Tendsto (fun z => -f z * A z * Complex.log (z - 1) ^ 2 / (2 * oneLogDen ^ 2) +
      f z * B z * Beta.sq z / 4) (𝓝 1) (𝓝 0) := by
    have ht := ((analytic_zeros_product_factor_sq hf hA hf0 hA0 hLp).neg.div_const (2 * oneLogDen ^ 2)).add
      (((hf.continuousAt.tendsto.mul hB.continuousAt.tendsto).mul hs).div_const 4)
    simpa using ht
  have he : Tendsto (fun z => -f z * C z * Complex.log (z - 1) ^ 2 / (2 * oneLogDen ^ 2) +
      f z * D z * Beta.sq z / 4) (𝓝 1) (𝓝 0) := by
    have ht := ((analytic_zeros_product_factor_sq hf hC hf0 hC0 hLp).neg.div_const (2 * oneLogDen ^ 2)).add
      (((hf.continuousAt.tendsto.mul hD.continuousAt.tendsto).mul hs).div_const 4)
    simpa using ht
  exact triangular_tendsto_one ha hb hc hd he

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
