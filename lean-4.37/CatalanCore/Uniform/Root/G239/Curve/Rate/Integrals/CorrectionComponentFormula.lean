module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.G239CorrectionMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.GapPathFacts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def correctedApprox (t : NodeParameter) (input : RootInput) (s : ℝ) : ℂ :=
  inputFunction input.approximation s-(familyCorrectionTerms t input s).getD 0 0

 theorem correction_component_formula (t : NodeParameter) (input : RootInput) (s : ℝ) :
    (familyCorrectionTerms t input s).getD 5 0=
      (if input.transformed then -((s-1/2:ℝ):ℂ)*correctedApprox t input s
        else correctedApprox t input s-(familyData t).yw)*cubicDerivative (familyData t).w s := by
  unfold correctedApprox
  dsimp only [familyCorrectionTerms,correctionTerms]
  simp only [List.getD_cons_zero,List.getD_cons_succ,scalar_integer,Int.cast_zero]
  rw [← scalar_cubicDerivative_path]
  cases ht : input.transformed <;> simp only [ht,Bool.false_eq_true,↓reduceIte,scalarOperations,id_eq] <;> ring

 theorem gap_derivative_error (n s a ε₀ ε₁ T : ℝ) (y₁ yw u₀ V₀ V₁ dt : ℂ)
    (hn : 0≤n) (hT : 0≤T) (hε₀ : 0≤ε₀) (hε₁ : 0≤ε₁)
    (h₀ : ‖u₀-V₀‖≤ε₀) (h₁ : ‖y₁-V₁‖≤ε₁) (hd : ‖dt‖≤T) :
    ‖n*((y₁-(yw+((s-a:ℝ):ℂ)*u₀))*dt).re-
      (n*((-((s-a:ℝ):ℂ)*V₀)*dt).re+n*((V₁-yw)*dt).re)‖≤
        n*T*ε₀*|s-a|+n*T*ε₁ := by
  have he : n*((y₁-(yw+((s-a:ℝ):ℂ)*u₀))*dt).re-
      (n*((-((s-a:ℝ):ℂ)*V₀)*dt).re+n*((V₁-yw)*dt).re)=
      n*(((y₁-V₁)-((s-a:ℝ):ℂ)*(u₀-V₀))*dt).re := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.add_re,Complex.add_im,Complex.mul_im]
    ring
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  calc
    _ ≤ n*‖((y₁-V₁)-((s-a:ℝ):ℂ)*(u₀-V₀))*dt‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn
    _ ≤ n*((‖y₁-V₁‖+‖((s-a:ℝ):ℂ)*(u₀-V₀)‖)*‖dt‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)) hn
    _ = n*((‖y₁-V₁‖+|s-a| *‖u₀-V₀‖)*‖dt‖) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ n*((ε₁+|s-a| *ε₀)*T) := by gcongr
    _ = _ := by ring

#print axioms correction_component_formula
#print axioms gap_derivative_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

