module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set

theorem positive_real_half_power {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ^ (1 / 2 : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (Complex.ofReal_cpow ht (1 / 2)).symm

theorem negative_real_half_power {t : ℝ} (ht : 0 ≤ t) :
    (-(t : ℂ)) ^ (1 / 2 : ℂ) = I * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hm : (-1 : ℂ) ^ (1 / 2 : ℂ) = I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    convert Complex.exp_pi_div_two_mul_I using 1 <;> congr 1 <;> ring
  rw [show -(t : ℂ) = (-1 : ℂ) * (t : ℂ) by ring,
    Complex.mul_ofReal_cpow (-1) ht, hm, positive_real_half_power ht]

theorem positive_real_half_re {t : ℝ} (ht : 0 ≤ t) (b : ℂ) :
    (2 * b * (t : ℂ) ^ (1 / 2 : ℂ)).re = 2 * b.re * t ^ (1 / 2 : ℝ) := by
  rw [positive_real_half_power ht]
  norm_num [Complex.mul_re]

theorem negative_real_half_re {t : ℝ} (ht : 0 ≤ t) (b : ℂ) :
    (2 * b * (-(t : ℂ)) ^ (1 / 2 : ℂ)).re = -2 * b.im * t ^ (1 / 2 : ℝ) := by
  rw [negative_real_half_power ht]
  norm_num [Complex.mul_re, Complex.mul_im]

theorem real_punctured_tendsto (e : ℝ) {S : Set ℝ} (hS : ∀ x ∈ S, x ≠ e) :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[S] e) (𝓝[≠] (e : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_injective.ne (hS x hx)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
