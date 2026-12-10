module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PolarOpening

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Set

theorem phase_re_eq {z : ℂ} (hz : z ≠ 0) :
    (AiryProof.phase z).re = (2/3 : ℝ)*Real.exp (Real.log ‖z‖*(3/2))*Real.cos (z.arg*(3/2)) := by
  simp [AiryProof.phase,Complex.cpow_def_of_ne_zero hz,Complex.exp_re,
    Complex.mul_re,Complex.mul_im,Complex.log_re,Complex.log_im] <;> ring

theorem phase_nonneg_lower_angle {z : ℂ} (him : z.im < 0) (hphase : 0 ≤ (AiryProof.phase z).re) :
    -Real.pi/3 ≤ z.arg := by
  have hz : z ≠ 0 := by intro h; simp [h] at him
  by_contra hn
  have ha : z.arg < -Real.pi/3 := lt_of_not_ge hn
  have hc : Real.cos (z.arg*(3/2)) < 0 := by
    rw [← Real.cos_neg]
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · linarith
    · linarith [Complex.neg_pi_lt_arg z]
  have hnegative : (AiryProof.phase z).re < 0 := by
    rw [phase_re_eq hz]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.exp_pos _)) hc
  linarith

theorem lower_polar_properties {r : ℝ} {w : ℂ} (hw : w ∈ polarRegion r (-Real.pi/3) 0) :
    0 < w.re ∧ w.im ≤ 0 ∧ 0 ≤ (AiryProof.phase w).re := by
  obtain ⟨p,hp,rfl⟩ := hw
  have hcos : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  have hsin : Real.sin p.2 ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hp.2.2
    (by linarith [hp.2.1,Real.pi_pos])
  have hnorm := polarPoint_norm hp.1.1.le
  have hw0 : polarPoint p ≠ 0 := by
    intro h
    rw [h,norm_zero] at hnorm
    linarith [hp.1.1]
  refine ⟨?_,?_,?_⟩
  · simpa [polarPoint,Complex.mul_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using mul_pos hp.1.1 hcos
  · simpa [polarPoint,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using mul_nonpos_of_nonneg_of_nonpos hp.1.1.le hsin
  · rw [phase_re_eq hw0,polarPoint_arg hp.1.1
      ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩]
    apply mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hp.2.1],by linarith [hp.2.2,Real.pi_pos]⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

