module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MinusOneRegular
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.CoefficientRealSign
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_positive_coefficient {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (hleft : ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im < 0 ∧ 0 < (boundaryValue (r 2) x).im) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (-1 : ℂ) ∧ AnalyticAt ℂ B (-1 : ℂ) ∧ A (-1)=0 ∧
      0 < (B (-1)).re ∧ (B (-1)).im=0 ∧
      ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
        (upperExtension (r 0) z)⁻¹=A z+B z*(z+1)^(1/2 : ℂ) ∧
        (upperExtension (r 2) z)⁻¹=A z-B z*(z+1)^(1/2 : ℂ) := by
  have hn (x : ℝ) (hx : x ∈ e.interval 1) := And.intro (ne_of_lt (hleft x hx).1) (ne_of_gt (hleft x hx).2)
  obtain ⟨A,B,hA,hB,hA0,hBn,he⟩ := minus_one_inverse_regular h r hra hrq hri hconj hn
  let a : ℝ := -1
  have hBc : ContinuousAt B (a : ℂ) := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hB.continuousAt
  have hBn' : B a ≠ 0 := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hBn
  have he' : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      (upperExtension (r 0) z)⁻¹=A z+B z*(z-a)^(1/2 : ℂ) ∧
      (upperExtension (r 2) z)⁻¹=A z-B z*(z-a)^(1/2 : ℂ) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add] using he
  have hdata : ∀ᶠ x : ℝ in 𝓝[Set.Iio a] a,
      star ((upperExtension (r 0) x)⁻¹)=(upperExtension (r 2) x)⁻¹ ∧ 0 < ((upperExtension (r 0) x)⁻¹).im := by
    have hLow : e.uL < a := e.order.1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hLow),self_mem_nhdsWithin] with x hxL hxR
    have hx : x ∈ e.interval 1 := ⟨hxL,hxR⟩
    simp only [upper_extension_real_value]
    have hc : star (boundaryValue (r 0) x)=boundaryValue (r 2) x := by
      simpa only [Equiv.swap_apply_left] using hconj x hx 0
    refine ⟨by rw [star_inv₀,hc],?_⟩
    have hneg := (hleft x hx).1
    have hnonzero : boundaryValue (r 0) x ≠ 0 := by intro hez; simpa [hez] using hneg
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr hneg) (Complex.normSq_pos.mpr hnonzero)
  have hs := half_power_coefficient_real_pos hBc hBn' he' hdata
  exact ⟨A,B,hA,hB,hA0,by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hs.1,
    by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hs.2,he⟩

#print axioms minus_one_positive_coefficient
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked