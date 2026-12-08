module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Tail

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Set Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable def polynomialField (V : ℂ → ℝ) (n : ℕ) (P : Polynomial ℂ) (z : ℂ) : ℝ :=
  ‖P.eval z‖^2*Real.exp (-(n:ℝ)*V z)

 theorem polynomialField_nonneg (V : ℂ → ℝ) (n : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    0≤polynomialField V n P z := by unfold polynomialField;positivity

 theorem polynomialField_continuous (V : ℂ → ℝ) (hV : Continuous V) (n : ℕ) (P : Polynomial ℂ) :
    Continuous (polynomialField V n P) := by unfold polynomialField;fun_prop

/-- One-variable polynomial-factor absorption, uniform in every coefficient.
Only the reference segment and the finite exponential moment of the contour
measure are needed in addition to the physical field's tail growth. -/
theorem polynomial_factor_lintegral_eventually {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (point : X → ℂ) (hpoint : Measurable point)
    (E : Set ℂ) (hsupport : ∀ᵐ x ∂μ,point x∈E)
    (K p : ℕ) (b : ℂ) (c a d M J : ℝ) (hc : 0<c) (ha : 0≤a) (hJ : 0≤J)
    (V : ℂ → ℝ) (hVcont : Continuous V)
    (hM : ∀ t ∈ Icc (0:ℝ) 1,V (b+(t:ℂ)*Complex.I)≤M)
    (hV : ∀ z ∈ E,c*‖z‖-a*Real.log (1+‖z‖)-d≤V z)
    (hexp : (∫⁻ x,ENNReal.ofReal (Real.exp (-‖point x‖)) ∂μ)≤ENNReal.ofReal J)
    (hsegment : ∀ n : ℕ,∀ P : Polynomial ℂ,
      ENNReal.ofReal (∫ t in Icc (0:ℝ) 1,polynomialField V n P (b+(t:ℂ)*Complex.I))≤
        ∫⁻ x,ENNReal.ofReal (polynomialField V n P (point x)) ∂μ) :
    ∃ A : ℝ,1≤A ∧ ∀ᶠ n : ℕ in atTop,∀ P : Polynomial ℂ,P.natDegree≤K*n →
      (∫⁻ x,ENNReal.ofReal ((1+‖point x‖)^p*polynomialField V n P (point x)) ∂μ)≤
        ENNReal.ofReal ((1+A*(n:ℝ))^p+J)*
        ∫⁻ x,ENNReal.ofReal (polynomialField V n P (point x)) ∂μ := by
  obtain ⟨A,hA,hfar⟩ := far_polynomial_eventually K p b c a d M hc ha V hVcont hM E hV
  refine ⟨A,hA,?_⟩
  filter_upwards [hfar] with n hn P hP
  let B : ℝ := (1+A*(n:ℝ))^p
  let I : ℝ := ∫ t in Icc (0:ℝ) 1,polynomialField V n P (b+(t:ℂ)*Complex.I)
  let F : X → ℝ≥0∞ := fun x=>ENNReal.ofReal (polynomialField V n P (point x))
  let G : X → ℝ≥0∞ := fun x=>ENNReal.ofReal (Real.exp (-‖point x‖))
  have hB : 0≤B := by
    have hA0 : 0≤A := by linarith
    dsimp [B]
    positivity
  have hI : 0≤I := integral_nonneg (fun t=>polynomialField_nonneg V n P _)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((polynomialField_continuous V hVcont n P).measurable.comp hpoint)
  have hG : Measurable G := by dsimp [G];fun_prop
  have hbound : ∀ᵐ x ∂μ,
      ENNReal.ofReal ((1+‖point x‖)^p*polynomialField V n P (point x))≤
        ENNReal.ofReal B*F x+G x*ENNReal.ofReal I := by
    filter_upwards [hsupport] with x hx
    have hreal : (1+‖point x‖)^p*polynomialField V n P (point x)≤
        B*polynomialField V n P (point x)+Real.exp (-‖point x‖)*I := by
      by_cases hr : ‖point x‖≤A*n
      · have hh := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+‖point x‖) (show 1+‖point x‖≤1+A*n by linarith) p)
          (polynomialField_nonneg V n P (point x))
        exact hh.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hI))
      · have hh := hn (K*n) le_rfl P hP (point x) hx (le_of_not_ge hr)
        exact hh.trans (le_add_of_nonneg_left (mul_nonneg hB (polynomialField_nonneg V n P (point x))))
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add (mul_nonneg hB (polynomialField_nonneg V n P (point x))) (mul_nonneg (Real.exp_pos _).le hI),
      ENNReal.ofReal_mul hB,ENNReal.ofReal_mul (Real.exp_pos _).le] at hh
    exact hh
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*F x+G x*ENNReal.ofReal I ∂μ := lintegral_mono_ae hbound
    _ = ENNReal.ofReal B*(∫⁻ x,F x ∂μ)+(∫⁻ x,G x ∂μ)*ENNReal.ofReal I := by
      rw [lintegral_add_left (show Measurable (fun x=>ENNReal.ofReal B*F x) from measurable_const.mul hF),lintegral_const_mul _ hF,lintegral_mul_const _ hG]
    _ ≤ ENNReal.ofReal B*(∫⁻ x,F x ∂μ)+ENNReal.ofReal J*(∫⁻ x,F x ∂μ) := by
      exact add_le_add le_rfl (mul_le_mul hexp (hsegment n P) bot_le bot_le)
    _ = _ := by rw [← add_mul,← ENNReal.ofReal_add hB hJ]

#print axioms polynomial_factor_lintegral_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor


