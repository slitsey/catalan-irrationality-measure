module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MinusOnePairForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.NormalizedCoefficient
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.EndpointLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.QuarticBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem minus_one_inverse_regular {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (hn : ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im ≠ 0 ∧ (boundaryValue (r 2) x).im ≠ 0) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (-1 : ℂ) ∧ AnalyticAt ℂ B (-1 : ℂ) ∧ A (-1)=0 ∧ B (-1) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
        (upperExtension (r 0) z)⁻¹=A z+B z*(z+1)^(1/2 : ℂ) ∧
        (upperExtension (r 2) z)⁻¹=A z-B z*(z+1)^(1/2 : ℂ) := by
  obtain ⟨A,B,hA,hB,he⟩ := minus_one_inverse_pair_form h r hra hrq hri hconj hn
  let a : ℝ := -1
  letI := upper_real_nhds_neBot a
  have hA' : AnalyticAt ℂ A (a : ℂ) := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hA
  have hB' : AnalyticAt ℂ B (a : ℂ) := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hB
  have he' : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      (upperExtension (r 0) z)⁻¹=A z+B z*(z-a)^(1/2 : ℂ) ∧
      (upperExtension (r 2) z)⁻¹=A z-B z*(z-a)^(1/2 : ℂ) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add] using he
  have hesc := minus_one_nonreal_branch_escapes h (r 0) (hra 0) (hrq 0) (fun x hx => (hn x hx).1)
  have ht0 : Tendsto (fun z : ℂ => (r 0 z)⁻¹) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 0) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hesc.2
  have htU : Tendsto (fun z : ℂ => (upperExtension (r 0) z)⁻¹)
      (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 0) := by
    apply ht0.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [upperExtension_upper (r 0) hz]
  have hA0 : A a=0 := tendsto_nhds_unique (pair_upper_limits hA' hB' he').1 htU
  have hfy : (d.reciprocalPolynomial a).derivative.eval (A a)=0 := by
    rw [hA0]
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using h.local_minus_one.2.1
  have hft : deriv (fun z => (d.reciprocalPolynomial z).eval (A a)) (a : ℂ) ≠ 0 := by
    rw [hA0]
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using h.local_minus_one.2.2.2
  have hnorm : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), 1 ≤ ‖r 0 z‖ := by
    have hh := (tendsto_norm_cobounded_atTop.comp hesc.1).eventually_ge_atTop (1 : ℝ)
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,Function.comp_def] using hh
  have hBn : B a ≠ 0 := by
    apply polynomial_pair_coefficient_nonzero hA' hB' (reciprocal_polynomial_analytic d (A a,(a : ℂ))).differentiableAt hfy hft
    filter_upwards [he'.filter_mono (upper_le_punctured_real a),hnorm,self_mem_nhdsWithin] with z hz hzn hzi
    have hnonzero : r 0 z ≠ 0 := by intro hez; norm_num [hez] at hzn
    have heq := (hz hzi.le).1
    rw [upperExtension_upper (r 0) hzi] at heq
    have hr := reciprocal_rescaling d hnonzero z
    rw [hrq 0 z hzi,mul_zero,heq] at hr
    simpa only [Complex.sqrt,one_div] using hr
  exact ⟨A,B,hA,hB,by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hA0,
    by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hBn,he⟩

#print axioms minus_one_inverse_regular
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked