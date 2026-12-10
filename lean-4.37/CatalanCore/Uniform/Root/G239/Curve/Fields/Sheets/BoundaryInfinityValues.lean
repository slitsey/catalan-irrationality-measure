module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryInfinityProfile
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFour
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ResidueOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryOrder

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_germs_eventually_infinity_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ))) (k : Fin 4) :
    ∀ᶠ x : ℝ in cobounded ℝ, HasUpperGerm (y k) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  filter_upwards [eventually_cobounded_le_norm (|e.uL|+|e.m₂|+1)] with x hx
  have hout : x < e.uL ∨ e.m₂ < x := by
    by_contra hn
    push_neg at hn
    have hax : |x| ≤ |e.uL|+|e.m₂| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self e.m₂,neg_abs_le e.uL,abs_nonneg e.m₂,abs_nonneg e.uL]
    simp only [Real.norm_eq_abs] at hx
    linarith
  rcases hout with hlt|hgt
  · have hx0 : x ≠ 0 := by linarith
    exact exists_upper_boundary_germ h 0 hlt hx0 (y k) (hra k) (hrq k)
  · have hx0 : x ≠ 0 := by linarith
    exact exists_upper_boundary_germ h 8 hgt hx0 (y k) (hra k) (hrq k)

theorem boundary_germs_eventually_infinity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (k : Fin 4) :
    ∀ᶠ x : ℝ in cobounded ℝ, HasUpperGerm (y k) x :=
  boundary_germs_eventually_infinity_core h hy.analytic hy.quartic hy.injective hy.mark_infty k

theorem boundary_infinity_profiles_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ))) (k : Fin 4) :
    Tendsto (fun x : ℝ => (x : ℂ)*boundaryValue (y k) x) (cobounded ℝ)
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)) :=
  boundary_infinity_profile_limit (hinfty k) (boundary_germs_eventually_infinity_core h hra hrq hri hinfty k)
    (fun _ => continuousAt_id)

theorem boundary_infinity_profiles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (k : Fin 4) :
    Tendsto (fun x : ℝ => (x : ℂ)*boundaryValue (y k) x) (cobounded ℝ)
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)) :=
  boundary_infinity_profiles_core h hy.analytic hy.quartic hy.injective hy.mark_infty k

theorem boundary_weighted_order_infinity_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (i j : Fin 4)
    (hij : (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i <
      (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) j) :
    ∀ᶠ x : ℝ in cobounded ℝ, x*(boundaryValue (y i) x).re < x*(boundaryValue (y j) x).re := by
  have hi := Complex.continuous_re.continuousAt.tendsto.comp (boundary_infinity_profiles_core h hra hrq hri hinfty i)
  have hj := Complex.continuous_re.continuousAt.tendsto.comp (boundary_infinity_profiles_core h hra hrq hri hinfty j)
  simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hi.eventually_lt hj hij

theorem boundary_weighted_order_infinity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (i j : Fin 4)
    (hij : (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i <
      (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) j) :
    ∀ᶠ x : ℝ in cobounded ℝ, x*(boundaryValue (y i) x).re < x*(boundaryValue (y j) x).re :=
  boundary_weighted_order_infinity_core h hy.analytic hy.quartic hy.injective hy.mark_infty i j hij

#print axioms boundary_infinity_profiles

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
