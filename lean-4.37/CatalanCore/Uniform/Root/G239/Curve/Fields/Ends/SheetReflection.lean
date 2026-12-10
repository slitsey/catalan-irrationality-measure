module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Reflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem sheet_reflected_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k l : Fin 4)
    {a ρ : ℝ} (hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a →
      ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0 ∧ Ends.sheet I k = l) :
    DifferentiableOn ℂ (reflectedPair (y k) (y l)) (ball (a : ℂ) ρ \ {(a : ℂ)}) := by
  intro z hz
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  rcases lt_trichotomy z.im 0 with him | him | him
  · have hs : 0 < (star z : ℂ).im := by simpa using neg_pos.mpr him
    have hd := (hy.y_holo l).differentiableAt (hopen.mem_nhds hs)
    have hd' : DifferentiableAt ℂ (fun w => star (y l (star w))) z := by
      simpa [Function.comp_def, Complex.star_def] using hd.conj_conj
    apply (hd'.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him] with w hw
    exact reflectedPair_lower _ _ hw
  · have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hza : z.re ≠ a := by
      intro ha
      apply hz.2
      simpa only [mem_singleton_iff, ← ha, ← he]
    obtain ⟨I,hIx,hx0,hIl⟩ := hreal z.re (by simpa only [← he] using hz.1) hza
    rw [he]
    have hd := (sheet_reflected_analytic hy I hIx hx0 k).differentiableAt
    simpa only [hIl] using hd.differentiableWithinAt (s := ball (a : ℂ) ρ \ {(a : ℂ)})
  · have hd := (hy.y_holo k).differentiableAt (hopen.mem_nhds him)
    apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hopen.mem_nhds him] with w hw
    exact reflectedPair_upper _ _ hw.le

theorem zero_reflected_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4)
    {ρ : ℝ} (hL : ρ < -e.cb) (hR : ρ < e.s₁) :
    DifferentiableOn ℂ (reflectedPair (y k) (y (Ends.sheet 3 k))) (ball (0 : ℂ) ρ \ {0}) := by
  apply sheet_reflected_holo hy k (Ends.sheet 3 k)
  intro x hx hx0
  have hn : |x| < ρ := by simpa only [Complex.ofReal_zero, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
  have hxL := (abs_lt.mp hn).1
  have hxR := (abs_lt.mp hn).2
  exact ⟨3, by change e.cb < x ∧ x < e.s₁; constructor <;> linarith, hx0, rfl⟩

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
