module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ParameterMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem constantValue_components (bases den : Powers) (a : ℤ×ℤ) :
    constantValue bases den a=
      (((a.1:ℝ)/(den.value bases:ℝ):ℝ):ℂ)+(((a.2:ℝ)/(den.value bases:ℝ):ℝ):ℂ)*Complex.I := by
  simp [constantValue,GaussianInt.toComplex_def',Complex.ofReal_div]
  <;> ring

theorem constantValue_re (bases den : Powers) (a : ℤ×ℤ) :
    (constantValue bases den a).re=(a.1:ℝ)/(den.value bases:ℝ) := by
  rw [constantValue_components]
  simp

theorem constantValue_im (bases den : Powers) (a : ℤ×ℤ) :
    (constantValue bases den a).im=(a.2:ℝ)/(den.value bases:ℝ) := by
  rw [constantValue_components]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
