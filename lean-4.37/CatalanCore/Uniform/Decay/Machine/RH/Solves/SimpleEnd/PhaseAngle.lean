module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Angles
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.SectorPullback

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Set

theorem phase_negative_angle {z : ℂ} (hz : (AiryProof.phase z).re < 0) :
    Real.pi/3 < |z.arg| := by
  have hz0 : z ≠ 0 := by
    intro h
    norm_num [h,AiryProof.phase] at hz
  have he : (AiryProof.phase z).re = (2/3 : ℝ)*
      Real.exp (Real.log ‖z‖ * (3/2)) * Real.cos (z.arg*(3/2)) := by
    simp [AiryProof.phase,Complex.cpow_def_of_ne_zero hz0,Complex.exp_re,
      Complex.mul_re,Complex.mul_im,Complex.log_re,Complex.log_im]
    <;> ring
  rw [he] at hz
  by_contra hn
  have harg := abs_le.mp (le_of_not_gt hn)
  have hc : 0 ≤ Real.cos (z.arg*(3/2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [harg.1],by linarith [harg.2]⟩
  have hp : 0 ≤ (2/3 : ℝ)*Real.exp (Real.log ‖z‖*(3/2))*Real.cos (z.arg*(3/2)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hc
  linarith

theorem sector_of_abs_angle {θ : ℝ} {z : ℂ}
    (hneg : z.im < 0) (hplain : |z.arg| ≤ Real.pi-θ) : z ∈ airySector θ 1 := by
  have ha : z.arg < 0 := Complex.arg_neg_iff.mpr hneg
  change -Real.pi+θ ≤ z.arg ∧ z.arg ≤ 0
  rw [abs_of_neg ha] at hplain
  constructor <;> linarith

theorem lens_sector_of_abs_angle {θ : ℝ} {z : ℂ}
    (hneg : z.im < 0) (hlens : Real.pi/3+θ ≤ |z.arg|) : z ∈ airySector θ 3 := by
  have ha : z.arg < 0 := Complex.arg_neg_iff.mpr hneg
  change -Real.pi < z.arg ∧ z.arg ≤ -(Real.pi/3+θ)
  rw [abs_of_neg ha] at hlens
  exact ⟨Complex.neg_pi_lt_arg z,by linarith⟩

theorem upper_sector_of_abs_angle {θ : ℝ} {z : ℂ}
    (hpos : 0 < z.im) (hplain : |z.arg| ≤ Real.pi-θ) : z ∈ airySector θ 0 := by
  have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hpos.le
  change 0 ≤ z.arg ∧ z.arg ≤ Real.pi-θ
  exact ⟨ha,by simpa only [abs_of_nonneg ha] using hplain⟩

theorem upper_lens_sector_of_abs_angle {θ : ℝ} {z : ℂ}
    (hpos : 0 < z.im) (hlens : Real.pi/3+θ ≤ |z.arg|) : z ∈ airySector θ 2 := by
  have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hpos.le
  change Real.pi/3+θ ≤ z.arg ∧ z.arg ≤ Real.pi
  exact ⟨by simpa only [abs_of_nonneg ha] using hlens,Complex.arg_le_pi z⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

