module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootBoundary

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

noncomputable def contourPhaseRoot (left : Bool) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  contourRoot left z * H z / (4 * rootCoefficient z)

theorem contourPhaseRoot_germ (left : Bool) {H : ℂ → ℂ} {x : ℝ}
    (hx : if left then x < -1 else -1 < x ∧ x < 0)
    (hH : AnalyticAt ℂ H (x : ℂ)) (hH0 : H x ≠ 0) :
    AnalyticAt ℂ (contourPhaseRoot left H) (x : ℂ) ∧ contourPhaseRoot left H x ≠ 0 := by
  have hx0 : x < 0 := by cases left; exact hx.2; exact lt_trans hx (by norm_num)
  have hxm : x ≠ -1 := by cases left; exact ne_of_gt hx.1; exact ne_of_lt hx
  have hxmc : (x : ℂ) ≠ -1 := by exact_mod_cast hxm
  have hxpc : (x : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt (lt_trans hx0 (by norm_num : (0 : ℝ) < 1)))
  have hr0 := rootCoefficient_ne_of_ne_one hxpc
  have hs0 := continued_sq_ne (contourRoot_square left (x : ℂ)) hxmc hxpc
  constructor
  · exact ((contourRoot_analyticAt left hx).fun_mul hH).fun_div
      (analyticAt_const.fun_mul (rootCoefficient_analyticAt_real hx0)) (mul_ne_zero (by norm_num) hr0)
  · exact div_ne_zero (mul_ne_zero hs0 hH0) (mul_ne_zero (by norm_num) hr0)

/-- The analytic band germ changes sign on the lower face; the gap germ does not. -/
theorem contourPhaseRoot_faces (left : Bool) (H : ℂ → ℂ) {z : ℂ}
    (hR : rootCoefficient z ≠ 0) :
    (0 < z.im → phaseRoot H z = contourPhaseRoot left H z) ∧
    (z.im < 0 → phaseRoot H z = if left then -contourPhaseRoot left H z else contourPhaseRoot left H z) := by
  constructor
  · intro him
    have hp := phaseRoot_factor H (ne_of_gt him)
    rw [if_pos him, (contourRoot_faces left z).1 him] at hp
    dsimp [contourPhaseRoot]
    apply (eq_div_iff (mul_ne_zero (by norm_num) hR)).mpr
    linear_combination 4 * hp
  · intro him
    have hp := phaseRoot_factor H (ne_of_lt him)
    rw [if_neg (not_lt.mpr him.le), (contourRoot_faces left z).2 him] at hp
    cases left
    · simp only [Bool.false_eq_true, ite_false] at hp ⊢
      dsimp [contourPhaseRoot]
      apply (eq_div_iff (mul_ne_zero (by norm_num) hR)).mpr
      linear_combination 4 * hp
    · simp only [ite_true] at hp ⊢
      dsimp [contourPhaseRoot]
      rw [← neg_div]
      apply (eq_div_iff (mul_ne_zero (by norm_num) hR)).mpr
      linear_combination 4 * hp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

