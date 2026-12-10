module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LeftImaginary
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SecondIntervalOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ZeroMatching
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem exists_zero_infinity_upper_ordered {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im}) ∧
      (∀ i z, 0 < z.im → d.G (r i z) z=0) ∧
      (∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) ∧
      (∀ i, Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
        (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℂ))) ∧
      (∀ i, Tendsto (fun z : ℂ => z*r i z) (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
        (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) i : ℂ))) ∧
      (∀ x < e.uL, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) := by
  obtain ⟨r,hra,hrq,hri,hm,hconj,ho,hbeta,hband⟩ := exists_infinity_upper_left_band_ordered h
  have hleft := left_band_imaginary_sign h r hra hrq hri hconj ho
  have horder := second_interval_order h r hra hrq hri hconj hleft hband
  have hzero := zero_marks_of_second_interval_order h r hra hrq hri horder
  exact ⟨r,hra,hrq,hri,hm,hzero,hbeta⟩

#print axioms exists_zero_infinity_upper_ordered
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked