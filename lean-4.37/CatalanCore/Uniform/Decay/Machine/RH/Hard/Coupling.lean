module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.ArcBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open Polynomial

/-- Extend a polynomial bound from a shrinking disc to a fixed point. -/
theorem coupling_bound (r H : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hH : 0 ≤ H)
    (m : ℕ) (p : Polynomial ℂ) (hp : p.natDegree ≤ m)
    (hb : ∀ z : ℂ, ‖z‖ ≤ r → ‖p.eval z‖ ≤ H) (x : ℂ) :
    ‖p.eval x‖ ≤ (m + 1) * H *
      (((‖x‖ + 1) * (Real.pi / 2) * (m + 1)) / r) ^ m := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let q : Polynomial ℂ := p.comp (C (r : ℂ) * X)
  have hq : q.natDegree ≤ m := by
    calc
      q.natDegree ≤ p.natDegree * (C (r : ℂ) * X).natDegree := natDegree_comp_le
      _ = p.natDegree := by rw [natDegree_C_mul_X _ hr0, mul_one]
      _ ≤ m := hp
  have hqb : ∀ φ ∈ Set.Icc (0 : ℝ) 1,
      ‖q.eval (Complex.exp (φ * Complex.I))‖ ≤ H := by
    intro φ _
    change ‖(p.comp (C (r : ℂ) * X)).eval _‖ ≤ H
    rw [eval_comp, eval_mul, eval_C, eval_X]
    apply hb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := arc_bound 0 1 H (by norm_num) (by linarith [Real.pi_gt_three]) hH m q hq
    (by simpa using hqb) (x / (r : ℂ))
  have hval : q.eval (x / (r : ℂ)) = p.eval x := by
    simp only [q, eval_comp, eval_mul, eval_C, eval_X]
    congr 1
    field_simp
  rw [hval] at h
  have hx : ‖x / (r : ℂ)‖ + 1 ≤ (‖x‖ + 1) / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply (le_div_iff₀ hr).mpr
    field_simp
    nlinarith
  have hbase : (‖x / (r : ℂ)‖ + 1) * (Real.pi / (2 * 1)) * (m + 1) ≤
      ((‖x‖ + 1) * (Real.pi / 2) * (m + 1)) / r := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ Real.pi / 2))
      (by positivity : (0 : ℝ) ≤ m + 1)
    convert hh using 1 <;> ring
  apply h.trans
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (by positivity) hbase m
  · positivity

end CatalanCore.Uniform.Decay.Machine.RH.Hard
