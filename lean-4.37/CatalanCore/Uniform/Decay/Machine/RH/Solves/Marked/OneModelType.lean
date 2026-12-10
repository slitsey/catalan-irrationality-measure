module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneEndpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGauge
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModelType

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem one_ball_intervals (e : Ends) {ρ : ℝ} (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1)
    (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) (hU : (x : ℂ) ∈ ball (1 : ℂ) ρ) :
    I = 5 ∨ I = 6 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  have ha : |x - 1| < ρ := by
    have hh : ‖(x : ℂ) - 1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hU
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
  fin_cases I <;> simp [Ends.interval] at hx
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | linarith

theorem one_ball_end (e : Ends) {ρ : ℝ} (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1)
    (p : ℝ × (Fin 4 → ℝ)) (hp : p ∈ e.endOrder) (hU : (p.1 : ℂ) ∈ ball (1 : ℂ) ρ) :
    p = (1, ![0, 0, 0, 0]) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  have ha : |p.1 - 1| < ρ := by
    have hh : ‖(p.1 : ℂ) - 1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hU
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
  simp only [Ends.endOrder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp at hlo hhi; linarith)

theorem one_ball_not_cobounded (ρ : ℝ) : ball (1 : ℂ) ρ ∉ cobounded ℂ := by
  intro h
  apply zero_ball_not_cobounded (ρ + 1)
  apply Filter.mem_of_superset h
  intro z hz
  have hzN : ‖z - 1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
  have hn : ‖z‖ ≤ ‖z - 1‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (z - 1) (1 : ℂ)
  have hh : ‖z‖ < ρ + 1 := by linarith
  simpa [mem_ball, dist_eq_norm] using hh

theorem one_model_core_entry (P : Parameters) (o : Offset P) (parity : Fin 2) (κ t z : ℂ)
    (I : Fin 9) (hI : I = 5 ∨ I = 6) (A : Mat) (r a : Fin 4) :
    (A * oneModelCore κ I) r a = A r (Ends.sheet I a) * weights P o parity κ t I a z := by
  rcases hI with rfl | rfl <;> fin_cases a <;>
    simp [oneModelCore, zeroLowerInverse, Ends.sheet, Equiv.swap_apply_def, weights,
      Matrix.mul_apply, Fin.sum_univ_succ]

theorem one_model_row (e : Ends) (P : Parameters) (o : Offset P) (parity : Fin 2)
    {κ : ℂ} (hκ : ‖κ‖ = 1) (t : ℂ) {ρ : ℝ} (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1)
    (v : ℤ) (r : Fin 4) :
    ModelRowOn e v (ball (1 : ℂ) ρ) (weights P o parity κ t)
      (fun a z => oneModel κ z r a) := by
  have hk := Weights.ne_zero_of_norm_eq_one hκ
  have hρ1 : ρ < 1 := by
    have ho := e.order
    linarith [ho.2.2.2.1, ho.2.2.2.2.1]
  constructor
  · intro a z hz
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    have hM := (oneModel_holo κ).analyticAt (hopen.mem_nhds hz.2)
    exact (SimpleEnd.frame_entry_analytic hM r a).differentiableAt.differentiableWithinAt
  · intro I x hx hxU a
    have hI := one_ball_intervals e hL hR I x hx hxU
    have hraw : ∃ A : ℂ → Mat, AnalyticAt ℂ A (x : ℂ) ∧ ∀ z : ℂ,
        (0 < z.im → oneModel κ z = A z) ∧
        (z.im < 0 → oneModel κ z * oneModelCore κ I = A z) := by
      rcases hI with rfl | rfl
      · have ho := e.order
        have hxx : -1 < x ∧ x < 1 := by
          change e.s₂ < x ∧ x < 1 at hx
          exact ⟨by linarith [ho.2.2.2.1, ho.2.2.2.2.1, hx.1], hx.2⟩
        simpa [oneModelCore] using oneModel_left_germ hk hxx
      · simpa [oneModelCore] using oneModel_right_germ hk hx.1
    obtain ⟨A, hA, he⟩ := hraw
    refine ⟨fun z => A z r a, SimpleEnd.frame_entry_analytic hA r a, Eventually.of_forall ?_⟩
    intro z
    constructor
    · intro him
      exact congrArg (fun M : Mat => M r a) ((he z).1 him)
    · intro him
      rw [← one_model_core_entry P o parity κ t z I hI]
      exact congrArg (fun M : Mat => M r a) ((he z).2 him)
  · intro p hp hpU a
    have hp1 := one_ball_end e hL hR p hp hpU
    subst p
    refine ⟨4, ?_⟩
    filter_upwards [oneModel_bounded_near_one] with z hz him
    have hb := (Matrix.norm_apply_le_linfty_opNorm (oneModel κ z) r a).trans (hz κ hκ)
    fin_cases a <;> simpa using hb
  · intro h0
    have hh : (1 : ℝ) < ρ := by simpa [mem_ball, dist_eq_norm] using h0
    linarith
  · intro h
    exact False.elim (one_ball_not_cobounded ρ h)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
