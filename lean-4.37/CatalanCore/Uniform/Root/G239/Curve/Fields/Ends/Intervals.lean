module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Set Metric
open CatalanCore.Uniform.Decay.Machine.RH

theorem exists_real_disc_radius {L a R : ℝ} (hL : L < a) (hR : a < R) (ha : a ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < a-L ∧ ρ < R-a ∧ ρ < |a| := by
  let r := min (a-L) (min (R-a) |a|)
  have hr : 0 < r := lt_min (sub_pos.mpr hL) (lt_min (sub_pos.mpr hR) (abs_pos.mpr ha))
  have hh : r / 2 < r := by linarith
  refine ⟨r/2, by positivity, ?_⟩
  exact (by simpa only [r,lt_min_iff] using hh)

theorem real_disc_sides {L a R ρ x : ℝ} (hL : ρ < a-L) (hR : ρ < R-a)
    (hρa : ρ < |a|) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ) (hxa : x ≠ a) :
    x ≠ 0 ∧ ((L < x ∧ x < a) ∨ (a < x ∧ x < R)) := by
  have hn : |x-a| < ρ := by
    simpa only [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx
  have hlo := (abs_lt.mp hn).1
  have hhi := (abs_lt.mp hn).2
  have hx0 : x ≠ 0 := by intro hh; rw [hh,zero_sub,abs_neg] at hn; linarith
  refine ⟨hx0, ?_⟩
  rcases lt_or_gt_of_ne hxa with h | h
  · exact Or.inl ⟨by linarith,h⟩
  · exact Or.inr ⟨h,by linarith⟩

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
