module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Set Complex

theorem chart_path_nonzero (a h : ℝ) (hh : 0<h) (p : ℕ) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    (s : ℂ)^p ≠ 0 ∧ infinityPath a h p s ≠ 0 ∧ infinityPath a h p s-1 ≠ 0 ∧
      infinityPath a h p s+Complex.I ≠ 0 := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs.1
  have hz := infinityPath_upper a hh p hs
  refine ⟨pow_ne_zero _ hsc,?_,?_,?_⟩
  · intro he; simpa [he] using hz
  · intro he
    have he' : infinityPath a h p s=1 := sub_eq_zero.mp he
    simpa [he'] using hz
  · intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
    linarith

theorem chart_path_numerator (a h : ℝ) (p : ℕ) (s : ℝ) (hs : s ≠ 0) :
    (a : ℂ)*(s : ℂ)^p+Complex.I*(h : ℂ)*(1-(s : ℂ))^p=
      infinityPath a h p s*(s : ℂ)^p := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  simp only [infinityPath,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,div_pow]
  field_simp [hsc] <;> ring

theorem chart_path_quotient (a h : ℝ) (p : ℕ) (s : ℝ) (hs : s ≠ 0) :
    ((a : ℂ)*(s : ℂ)^p+Complex.I*(h : ℂ)*(1-(s : ℂ))^p)/(s : ℂ)^p=
      infinityPath a h p s := by
  rw [chart_path_numerator a h p s hs]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_injective.ne hs))

theorem chart_path_shifted_numerator (a h : ℝ) (p : ℕ) (s : ℝ) (hs : s ≠ 0) :
    (a : ℂ)*(s : ℂ)^p+Complex.I*(h : ℂ)*(1-(s : ℂ))^p+Complex.I*(s : ℂ)^p=
      (infinityPath a h p s+Complex.I)*(s : ℂ)^p := by
  rw [chart_path_numerator a h p s hs]
  ring

#print axioms chart_path_nonzero
#print axioms chart_path_quotient
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source