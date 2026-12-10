module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.UpperGerm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set

theorem reflectedPair_holo {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → AnalyticAt ℂ (reflectedPair f g) (x : ℂ)) :
    DifferentiableOn ℂ (reflectedPair f g) U := by
  intro z hz
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  rcases lt_trichotomy z.im 0 with him | him | him
  · have hs : 0 < (star z : ℂ).im := by simpa using neg_pos.mpr him
    have hd := hg.differentiableAt (hopen.mem_nhds hs)
    have hd' : DifferentiableAt ℂ (fun w => star (g (star w))) z := by
      simpa [Function.comp_def, Complex.star_def] using hd.conj_conj
    apply (hd'.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him] with w hw
    exact reflectedPair_lower _ _ hw
  · have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hd := (hreal z.re (by simpa only [← he] using hz)).differentiableAt
    rw [he]
    exact hd.differentiableWithinAt
  · have hd := hf.differentiableAt (hopen.mem_nhds him)
    apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hopen.mem_nhds him] with w hw
    exact reflectedPair_upper _ _ hw.le

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
