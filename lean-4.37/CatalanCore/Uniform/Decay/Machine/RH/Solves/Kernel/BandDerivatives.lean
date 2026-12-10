module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LogDerivative

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

noncomputable def upperRowPhase {P : Parameters} (C : Curve P) (z : ℂ) : ℝ :=
  (C.g 0 z - C.g 2 z).re - (P.g0 / P.n0 : ℝ) * Real.log ‖Beta.z₂ z‖ +
    (P.h0 / P.n0 : ℝ) * Real.log ‖1 - 1 / z‖ -
    ((P.n0 + P.b0 + P.q0 + P.g0) / P.n0 : ℝ) * Real.log ‖z‖

noncomputable def upperColumnPhase {P : Parameters} (C : Curve P) (z : ℂ) : ℝ :=
  (C.g 2 z - C.g 3 z).re + (P.b0 / P.n0 : ℝ) * Real.log ‖z‖ +
    (P.q0 / P.n0 : ℝ) * Real.log ‖1 - z‖

/-- Differentiation along any real curve cancels all elementary column fields. -/
theorem upperColumnPhase_derivative {P : Parameters} (C : Curve P) {v : ℝ → ℂ} {v' : ℂ} {s : ℝ}
    (hv : HasDerivAt v v' s) (hz : 0 < (v s).im) :
    HasDerivAt (fun r => upperColumnPhase C (v r)) (v' * (C.y 2 (v s) - C.y 3 (v s))).re s := by
  have h0 : v s ≠ 0 := by intro h; simpa [h] using hz
  have h1 : v s ≠ 1 := by intro h; simpa [h] using hz
  have hg := (complex_derivative_comp_real (C.g_deriv 2 (v s) hz) hv).sub
    (complex_derivative_comp_real (C.g_deriv 3 (v s) hz) hv)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg
  have hl0 := (hasDerivAt_log_norm hv h0).const_mul (P.b0 / P.n0 : ℝ)
  have hl1 := (hasDerivAt_log_norm ((hasDerivAt_const s (1 : ℂ)).sub hv)
    (sub_ne_zero.mpr (Ne.symm h1))).const_mul (P.q0 / P.n0 : ℝ)
  convert (hre.add hl0).add hl1 using 1
  · rfl
  · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, Complex.reCLM_apply, add_zero] 
    have he : (C.y 2 (v s) * v' -
        (C.y 3 (v s) + (P.b0 / P.n0 : ℝ) / v s + (P.q0 / P.n0 : ℝ) / (v s - 1)) * v') +
        (P.b0 / P.n0 : ℝ) * (v' / v s) + (P.q0 / P.n0 : ℝ) * (-v' / (1 - v s)) =
        v' * (C.y 2 (v s) - C.y 3 (v s)) := by
      field_simp [h0, sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
      ring
    have hh := congrArg Complex.re he
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re, add_assoc, sub_eq_add_neg] using hh.symm

/-- Differentiation along any real curve cancels all elementary row fields. -/
theorem upperRowPhase_derivative {P : Parameters} (hP : Admissible P) (C : Curve P)
    {v : ℝ → ℂ} {v' : ℂ} {s : ℝ} (hv : HasDerivAt v v' s) (hz : 0 < (v s).im) :
    HasDerivAt (fun r => upperRowPhase C (v r)) (v' * (C.y 0 (v s) - C.y 2 (v s))).re s := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP.1
  have h0 : v s ≠ 0 := by intro h; simpa [h] using hz
  have h1 : v s ≠ 1 := by intro h; simpa [h] using hz
  have hphi : 1 - 1 / v s ≠ 0 := by
    intro hh
    apply h1
    field_simp [h0] at hh
    linear_combination hh
  have hg := (complex_derivative_comp_real (C.g_deriv 0 (v s) hz) hv).sub
    (complex_derivative_comp_real (C.g_deriv 2 (v s) hz) hv)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg
  have hlz := (log_z₂_derivative hv hz).const_mul (P.g0 / P.n0 : ℝ)
  have hl0 := (hasDerivAt_log_norm hv h0).const_mul
    ((P.n0 + P.b0 + P.q0 + P.g0) / P.n0 : ℝ)
  have hphid := (hasDerivAt_const s (1 : ℂ)).sub ((hasDerivAt_const s (1 : ℂ)).div hv h0)
  have hlphi := (hasDerivAt_log_norm hphid hphi).const_mul (P.h0 / P.n0 : ℝ)
  convert ((hre.sub hlz).add hlphi).sub hl0 using 1
  · rfl
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.reCLM_apply, add_zero]
    have he :
        ((C.y 0 (v s) + (P.g0 / P.n0 : ℝ) / Beta.sq (v s) -
          (P.h0 / P.n0 : ℝ) / (v s - 1) +
          ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / v s) * v' - C.y 2 (v s) * v') -
        (P.g0 / P.n0 : ℝ) * (v' / Beta.sq (v s)) +
        (P.h0 / P.n0 : ℝ) * ((0 * v s - 1 * v') / v s ^ 2 * (-1) / (1 - 1 / v s)) -
        ((P.n0 + P.b0 + P.q0 + P.g0) / P.n0 : ℝ) * (v' / v s) =
        v' * (C.y 0 (v s) - C.y 2 (v s)) := by
      push_cast
      field_simp [hn, h0, sub_ne_zero.mpr h1, hphi]
      ring
    have hh := congrArg Complex.re he
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re, add_assoc, sub_eq_add_neg] using hh.symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

