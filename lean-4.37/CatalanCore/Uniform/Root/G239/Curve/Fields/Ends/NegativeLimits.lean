module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.EndpointLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.FactorLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem sub_div_sqrt_tendsto_zero (e : ℂ) :
    Tendsto (fun z : ℂ => (z-e) / Complex.sqrt (z-e)) (𝓝 e) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [sub_div_sqrt_norm]
  have hc : Continuous (fun z : ℂ => Real.sqrt ‖z-e‖) := by fun_prop
  simpa only [sub_self,norm_zero,Real.sqrt_zero] using hc.tendsto e

theorem vanishing_div_sqrt_tendsto_zero {B : ℂ → ℂ} {e : ℂ} (hB : DifferentiableAt ℂ B e) (hB0 : B e = 0) :
    Tendsto (fun z : ℂ => B z * (z-e) ^ (-1/2 : ℂ)) (𝓝[≠] e) (𝓝 0) := by
  have ht := hB.hasDerivAt.tendsto_slope.mul
    ((sub_div_sqrt_tendsto_zero e).mono_left nhdsWithin_le_nhds)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hze : z - e ≠ 0 := sub_ne_zero.mpr (by simpa only [mem_compl_iff,mem_singleton_iff] using hz)
  have hp : (z-e) ^ (-1/2 : ℂ) = (Complex.sqrt (z-e))⁻¹ := by
    rw [show (-1/2 : ℂ) = -(2⁻¹ : ℂ) by norm_num,Complex.cpow_neg]
    rfl
  rw [hp]
  simp only [slope,hB0,sub_zero,vsub_eq_sub,smul_eq_mul]
  field_simp [hze,sqrt_ne_zero hze]
  <;> ring

theorem negative_pair_upper_limits {f g A B : ℂ → ℂ} {e : ℝ}
    (hA : AnalyticAt ℂ A (e : ℂ)) (hB : AnalyticAt ℂ B (e : ℂ)) (hB0 : B e = 0)
    (he : ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im →
      f z = A z + B z * (z-e) ^ (-1/2 : ℂ) ∧ g z = A z - B z * (z-e) ^ (-1/2 : ℂ)) :
    Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (A e)) ∧
    Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (A e)) := by
  have htA := hA.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ) ≤ 𝓝 (e : ℂ))
  have htB := (vanishing_div_sqrt_tendsto_zero hB.differentiableAt hB0).mono_left (upper_le_punctured_real e)
  have htPlus := htA.add htB
  have htMinus := htA.sub htB
  simp only [add_zero,sub_zero] at htPlus htMinus
  constructor
  · apply htPlus.congr'
    filter_upwards [he.filter_mono (upper_le_punctured_real e),self_mem_nhdsWithin] with z hz him
    exact (hz him.le).1.symm
  · apply htMinus.congr'
    filter_upwards [he.filter_mono (upper_le_punctured_real e),self_mem_nhdsWithin] with z hz him
    exact (hz him.le).2.symm

theorem minus_one_coefficient_ne_zero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A (-1)) (hB : AnalyticAt ℂ B (-1))
    (he : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
      y 0 z = A z + B z * (z+1) ^ (-1/2 : ℂ) ∧ y 2 z = A z - B z * (z+1) ^ (-1/2 : ℂ))
    (h1 : PoleAt 0 (-1) (y 1)) (h3 : PoleAt 0 (-1) (y 3)) : B (-1) ≠ 0 := by
  classical
  intro hB0
  have hp := negative_pair_upper_limits (e := (-1 : ℝ)) (by simpa using hA) (by simpa using hB)
    (by simpa using hB0) (by simpa using he)
  have hex (q : Fin 4) : ∃ v : ℂ, Tendsto (y q) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (𝓝 v) := by
    by_cases hq0 : q = 0
    · subst q
      exact ⟨A (-1),by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hp.1⟩
    by_cases hq2 : q = 2
    · subst q
      exact ⟨A (-1),by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hp.2⟩
    have hqs : q = 1 ∨ q = 3 := by fin_cases q <;> simp_all
    rcases hqs with rfl | rfl
    · obtain ⟨F,hF,he,ht⟩ := poleAt_zero_upper_limit h1
      exact ⟨F (-1),by simpa using ht⟩
    · obtain ⟨F,hF,he,ht⟩ := poleAt_zero_upper_limit h3
      exact ⟨F (-1),by simpa using ht⟩
  choose V hV using hex
  have hall (w : ℂ) : d.G w (-1) = 0 := by
    have hh := quartic_factorization_at_limit h hy (a := (-1 : ℝ)) V (by simpa using hV) w
    simpa using hh
  have hz : d.GPolynomial (-1) = 0 := Polynomial.funext (fun w => by simpa only [AlgebraicData.G,eval_zero] using hall w)
  have hdeg := h.regular_minus_one.1
  rw [hz] at hdeg
  norm_num at hdeg

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
