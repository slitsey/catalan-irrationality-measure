module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology

theorem upper_bounded_subpole {f : ℂ → ℂ} {e : ℝ} {A : ℝ}
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), ‖f z‖ ≤ A) :
    Tendsto (fun z : ℂ => (z - e) * f z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun z : ℂ => ‖z - (e : ℂ)‖ * A) := by fun_prop
  have ht : Tendsto (fun z : ℂ => ‖z - (e : ℂ)‖ * A)
      (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using (hc.tendsto (e : ℂ)).mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg _)) _ ht
  filter_upwards [hb] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem pairCoefficient_subpole_of_bounded {f g : ℂ → ℂ} {e A : ℝ}
    (hb : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), ‖f z‖ ≤ A ∧ ‖g z‖ ≤ A) :
    Tendsto (fun z : ℂ => (z - e) * pairCoefficient f g e false z)
      (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun z : ℂ => A * Real.sqrt ‖z - (e : ℂ)‖) := by fun_prop
  have ht : Tendsto (fun z : ℂ => A * Real.sqrt ‖z - (e : ℂ)‖)
      (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.sqrt_zero, mul_zero] using (hc.tendsto (e : ℂ)).mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg _)) _ ht
  filter_upwards [hb] with z hz
  have he : (z-e) * pairCoefficient f g e false z = ((f z - g z) / 2) * ((z-e) / Complex.sqrt (z-e)) := by
    dsimp [pairCoefficient]
    ring
  rw [he, norm_mul, sub_div_sqrt_norm]
  have hdiff : ‖(f z - g z) / 2‖ ≤ A := by
    rw [norm_div]
    norm_num
    have hh := norm_sub_le (f z) (g z)
    linarith [hz.1,hz.2]
  exact mul_le_mul_of_nonneg_right hdiff (Real.sqrt_nonneg _)

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
