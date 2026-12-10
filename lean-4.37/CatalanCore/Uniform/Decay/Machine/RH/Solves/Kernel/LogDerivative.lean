module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Fields

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex

theorem complex_derivative_comp_real {f : ℂ → ℂ} {v : ℝ → ℂ} {f' v' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' (v s)) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => f (v r)) (f' * v') s := by
  simpa [Function.comp_def, smul_eq_mul] using hf.complexToReal_fderiv.comp_hasDerivAt s hv

/-- The logarithmic modulus of the outer Joukowski root has differential Re(dz/sq(z)). -/
theorem log_z₂_derivative {v : ℝ → ℂ} {v' : ℂ} {s : ℝ} (hv : HasDerivAt v v' s)
    (hz : 0 < (v s).im) :
    HasDerivAt (fun r => Real.log ‖Beta.z₂ (v r)‖) (v' / Beta.sq (v s)).re s := by
  have hm : v s ≠ -1 := by intro h; simpa [h] using hz
  have hp : v s ≠ 1 := by intro h; simpa [h] using hz
  have hs : Beta.sqUpper (v s) ≠ 0 := Beta.sqUpper_ne_zero hm hp
  have hminus : -I * (v s - 1) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hz
  have hplus : -I * (v s + 1) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hz
  have hd := (hasDerivAt_id (v s)).add (Beta.hasDerivAt_sqUpper hminus hplus hs)
  have hcomp := complex_derivative_comp_real hd hv
  have hh := hasDerivAt_log_norm hcomp (Beta.add_sqUpper_ne_zero (v s))
  have he : ((1 + v s / Beta.sqUpper (v s)) * v') / (v s + Beta.sqUpper (v s)) =
      v' / Beta.sqUpper (v s) := by
    field_simp [hs, Beta.add_sqUpper_ne_zero (v s)]
    ring
  simp only [Pi.add_apply, id_eq] at hh
  rw [he, Beta.sqUpper_eq_sq hz.le] at hh
  apply hh.congr_of_eventuallyEq
  have hevent : ∀ᶠ r in 𝓝 s, 0 < (v r).im := (Complex.continuous_im.continuousAt.comp hv.continuousAt).eventually (lt_mem_nhds hz)
  filter_upwards [hevent] with r hr
  simp only [Beta.z₂, Beta.sqUpper_eq_sq hr.le]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof



