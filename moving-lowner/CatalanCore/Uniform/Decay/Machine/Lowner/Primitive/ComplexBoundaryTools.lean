module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
open Filter Topology Set

private theorem norm_clog_bound (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
  calc
    _ ≤ ‖(Real.log ‖z‖ : ℂ)‖+‖(Complex.arg z : ℂ)*Complex.I‖ := norm_add_le _ _
    _ ≤ _ := by simpa using add_le_add_left (Complex.abs_arg_le_pi z) |Real.log ‖z‖|

/-- The quadratic logarithmic singularity is removable, independently of its branch cut. -/
theorem quadratic_log_tendsto_zero :
    Tendsto (fun z : ℂ => z^2*Complex.log z) (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0 : ℂ)
  have hl : Tendsto (fun z : ℂ => ‖z‖*Real.log ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using Real.continuous_mul_log.continuousAt.tendsto.comp hn
  have hb : Tendsto (fun z : ℂ => ‖z‖*|‖z‖*Real.log ‖z‖|+‖z‖^2*Real.pi)
      (𝓝 0) (𝓝 0) := by
    simpa using (hn.mul hl.abs).add ((hn.pow 2).mul_const Real.pi)
  apply squeeze_zero_norm _ hb
  intro z
  calc
    _ = ‖z‖^2*‖Complex.log z‖ := by rw [norm_mul,norm_pow]
    _ ≤ ‖z‖^2*(|Real.log ‖z‖|+Real.pi) :=
      mul_le_mul_of_nonneg_left (norm_clog_bound z) (sq_nonneg _)
    _ = _ := by rw [abs_mul,abs_of_nonneg (norm_nonneg z)]; ring

 theorem norm_log_inv (z : ℂ) : ‖Complex.log z⁻¹‖ = ‖Complex.log z‖ := by
  rw [Complex.log_inv_eq_ite]
  split_ifs <;> simp

/-- A polynomial factor cancels the zero or pole of a logarithmic ratio. -/
theorem logarithmicProduct_tendsto_zero {α : Type*} {l : Filter α}
    {g h : α → ℂ} {b : ℂ} (hg : Tendsto g l (𝓝 0)) (hh : Tendsto h l (𝓝 b))
    (hb : b≠0) : Tendsto (fun u => (g u*h u)^2*Complex.log (g u/h u)) l (𝓝 0) := by
  have hr := hg.div hh hb
  have hq := quadratic_log_tendsto_zero.comp (by simpa using hr)
  have hp := (hh.pow 4).mul hq
  simp only [mul_zero] at hp
  apply hp.congr'
  filter_upwards [hh.eventually (eventually_ne_nhds hb)] with u hu
  dsimp only [Function.comp_def,Pi.div_apply]
  field_simp [hu]
  <;> ring

 theorem logarithmicProduct_pole_tendsto_zero {α : Type*} {l : Filter α}
    {g h : α → ℂ} {b : ℂ} (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 0))
    (hb : b≠0) : Tendsto (fun u => (g u*h u)^2*Complex.log (g u/h u)) l (𝓝 0) := by
  have hz := logarithmicProduct_tendsto_zero hh hg hb
  have hn := hz.norm
  simp only [norm_zero] at hn
  apply squeeze_zero_norm _ hn
  intro u
  apply le_of_eq
  rw [norm_mul,norm_mul,show h u/g u=(g u/h u)⁻¹ by simp [div_eq_mul_inv,mul_comm],norm_log_inv]
  simp only [mul_comm]

/-- The principal logarithm is continuous on the closed upper half-plane away from zero. -/
theorem log_continuousWithinAt_upper {z : ℂ} (hz : 0≤z.im) (hz0 : z≠0) :
    ContinuousWithinAt Complex.log {u : ℂ | 0≤u.im} z := by
  by_cases hi : z.im=0
  · by_cases hr : 0<z.re
    · exact (continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hr))).continuousWithinAt
    · have hn : z.re<0 := by
        have : z.re≠0 := by intro he; apply hz0; exact Complex.ext he hi
        exact lt_of_le_of_ne (le_of_not_gt hr) this
      exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero hn hi
  · exact (continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inr hi))).continuousWithinAt

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


