module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

/-- The derivative of the logarithmic modulus does not require a choice of argument. -/
theorem hasDerivAt_log_norm {f : ℝ → ℂ} {v : ℂ} {x : ℝ}
    (hf : HasDerivAt f v x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) (v / f x).re x := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsq := (hre.pow 2).add (him.pow 2)
  have hsval (t : ℝ) : (f t).re ^ 2 + (f t).im ^ 2 = ‖f t‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hsne : (f x).re ^ 2 + (f x).im ^ 2 ≠ 0 := by
    rw [hsval]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hsq' : HasDerivAt (fun t => (f t).re ^ 2 + (f t).im ^ 2)
      (2 * (f x).re * v.re + 2 * (f x).im * v.im) x := by
    convert hsq using 1
    · ext t
      simp [Function.comp_def]
    · simp
  have hh := (hsq'.log hsne).const_mul (1 / 2 : ℝ)
  convert hh using 1
  · ext t
    rw [hsval, Real.log_pow]
    ring
  · simp only [Complex.div_re, Complex.normSq_apply]
    ring

end CatalanCore.Uniform.Decay.Machine.RH


