module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LeftPairForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PairCritical
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.CoefficientSign
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryReality
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem left_endpoint_coefficient_sign {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (horder : ∀ x < e.uL, (boundaryValue (r 2) x).re < (boundaryValue (r 0) x).re) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (e.uL : ℂ) ∧ AnalyticAt ℂ B (e.uL : ℂ) ∧
      (B e.uL).re=0 ∧ (B e.uL).im < 0 ∧
      ∀ᶠ z in 𝓝[≠] (e.uL : ℂ), 0 ≤ z.im →
        upperExtension (r 0) z=A z+B z*(z-e.uL)^(1/2 : ℂ) ∧
        upperExtension (r 2) z=A z-B z*(z-e.uL)^(1/2 : ℂ) := by
  obtain ⟨A,B,hA,hB,he⟩ := left_endpoint_pair_form h r hra hrq hri hconj
  have hn := quartic_pair_coefficient_nonzero h (a := e.uL) (by simp) r hrq hri 0 2 (by decide) hA hB he
  have hswap : ∀ᶠ z in 𝓝[≠] (e.uL : ℂ), 0 ≤ z.im →
      upperExtension (r 2) z=A z+(-B z)*(z-e.uL)^(1/2 : ℂ) ∧
      upperExtension (r 0) z=A z-(-B z)*(z-e.uL)^(1/2 : ℂ) := by
    filter_upwards [he] with z hz hzi
    constructor
    · simpa only [neg_mul,sub_eq_add_neg] using (hz hzi).2
    · simpa only [neg_mul,sub_neg_eq_add] using (hz hzi).1
  have hrealorder : ∀ᶠ x : ℝ in 𝓝[Set.Iio e.uL] e.uL,
      (upperExtension (r 2) x).im=0 ∧ (upperExtension (r 0) x).im=0 ∧
        (upperExtension (r 2) x).re < (upperExtension (r 0) x).re := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < e.uL at hx
    have ho := e.order.1
    have hx0 : x ≠ 0 := by intro he; rw [he] at hx; linarith
    have hxca : x ≠ d.ca := by
      intro he; rw [he] at hx; have hca := h.ca_between.1; have hs := e.order.2.2.2.1; linarith
    have hr := boundary_all_real_of_count_four_core h r hra hrq hri 0 hx hx0 hxca (by decide)
    simp only [upper_extension_real_value]
    exact ⟨hr 2,hr 0,horder x hx⟩
  have hsign : (-(B e.uL)).re=0 ∧ 0 < (-(B e.uL)).im :=
    half_power_coefficient_sign (B := fun z => -B z) hB.continuousAt.neg (neg_ne_zero.mpr hn.2.2) hswap hrealorder
  simp only [Complex.neg_re,Complex.neg_im] at hsign
  exact ⟨A,B,hA,hB,by linarith [hsign.1],by linarith [hsign.2],he⟩

#print axioms left_endpoint_coefficient_sign
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked