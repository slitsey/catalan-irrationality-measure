module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem reflectedPair_holo_on_disc {f g : ℂ → ℂ} {a ρ : ℝ}
    (hf : DifferentiableOn ℂ f (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}))
    (hg : DifferentiableOn ℂ g (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → AnalyticAt ℂ (reflectedPair f g) (x : ℂ)) :
    DifferentiableOn ℂ (reflectedPair f g) (ball (a : ℂ) ρ \ {(a : ℂ)}) := by
  intro z hz
  have hU : IsOpen (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  rcases lt_trichotomy z.im 0 with him|him|him
  · have hs : 0 < (star z : ℂ).im := by simpa using neg_pos.mpr him
    have hsB : star z ∈ ball (a : ℂ) ρ := by
      simpa only [Metric.mem_ball,Complex.star_def,Complex.dist_conj_comm,Complex.conj_ofReal] using hz.1
    have hd := hg.differentiableAt (hU.mem_nhds ⟨hsB,hs⟩)
    have hd' : DifferentiableAt ℂ (fun w => star (g (star w))) z := by
      simpa [Function.comp_def,Complex.star_def] using hd.conj_conj
    apply (hd'.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him] with w hw
    exact reflectedPair_lower _ _ hw
  · have he : z=(z.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hd := (hreal z.re (by simpa only [← he] using hz)).differentiableAt
    rw [he]
    exact hd.differentiableWithinAt
  · have hd := hf.differentiableAt (hU.mem_nhds ⟨hz.1,him⟩)
    apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him] with w hw
    exact reflectedPair_upper _ _ hw.le

theorem pairCoefficient_holo_on_disc {f g : ℂ → ℂ} {ρ : ℝ} (a : ℝ) (b : Bool)
    (hf : DifferentiableOn ℂ f (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}))
    (hg : DifferentiableOn ℂ g (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im})) :
    DifferentiableOn ℂ (pairCoefficient f g a b) (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) := by
  have hs : DifferentiableOn ℂ (fun z : ℂ => Complex.sqrt (z-a)) (ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) := by
    intro z hz
    have hd := (differentiableAt_id.sub_const (a : ℂ)).cpow_const
      (Or.inr (by simpa using hz.2.ne' : (z-(a : ℂ)).im ≠ 0)) (c := (2 : ℂ)⁻¹)
    exact hd.differentiableWithinAt
  have hn (z : ℂ) (hz : z ∈ ball (a : ℂ) ρ ∩ {z : ℂ | 0 < z.im}) : Complex.sqrt (z-a) ≠ 0 := by
    apply sqrt_ne_zero
    intro he
    have hh := congrArg Complex.im (sub_eq_zero.mp he)
    simp only [Complex.ofReal_im] at hh
    exact (ne_of_gt hz.2) hh
  cases b
  · exact ((hf.sub hg).div_const 2).mul (hs.inv hn)
  · exact ((hf.sub hg).div_const 2).mul hs

#print axioms reflectedPair_holo_on_disc
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked