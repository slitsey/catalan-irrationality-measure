module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneModelType

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Set Metric

theorem one_radius_lt_one (e : Ends) {ρ : ℝ} (hL : ρ < 1 - e.s₂) : ρ < 1 := by
  have ho := e.order
  linarith [ho.2.2.2.1, ho.2.2.2.2.1]

theorem one_real_interval (e : Ends) {ρ : ℝ} (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1)
    {x : ℝ} (hx : (x : ℂ) ∈ ball (1 : ℂ) ρ) (hx1 : x ≠ 1) :
    ∃ I : Fin 9, (I = 5 ∨ I = 6) ∧ x ∈ e.interval I := by
  have ha : |x - 1| < ρ := by
    have hh : ‖(x : ℂ) - 1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hx
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
  have hxL : e.s₂ < x := by linarith
  have hxR : x < e.m₁ := by linarith
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · exact ⟨5, Or.inl rfl, hxL, hlt⟩
  · exact ⟨6, Or.inr rfl, hgt, hxR⟩

theorem one_ball_regular {ρ : ℝ} (hρ1 : ρ < 1) :
    (-1 : ℂ) ∉ ball (1 : ℂ) ρ ∧ (0 : ℂ) ∉ ball (1 : ℂ) ρ := by
  constructor <;> intro h
  · have hn : ‖(-1 : ℂ) - 1‖ = (2 : ℝ) := by norm_num
    have hh : (2 : ℝ) < ρ := by simpa only [mem_ball, dist_eq_norm, hn] using h
    linarith
  · have hh : (1 : ℝ) < ρ := by simpa [mem_ball, dist_eq_norm] using h
    linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
