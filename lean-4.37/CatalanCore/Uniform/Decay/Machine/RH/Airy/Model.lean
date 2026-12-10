module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Scalar

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.AiryProof

open Complex Matrix
open AiryPort AiryPort.R7

def rotated (ν z : ℂ) : ℂ := ν * airyAi (ν * z)

theorem rotated_deriv (ν z : ℂ) :
    deriv (rotated ν) z = ν ^ 2 * deriv airyAi (ν * z) := by
  have h := ((differentiable_airyAi (ν * z)).hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul ν)).const_mul ν
  unfold rotated
  have hh := h.congr_deriv (show ν * (deriv airyAi (ν * z) * (ν * 1)) =
      ν ^ 2 * deriv airyAi (ν * z) by ring)
  simpa only [Function.comp_def] using hh.deriv

theorem rotated_differentiable (ν : ℂ) : Differentiable ℂ (rotated ν) :=
  differentiable_rotAi ν

theorem rotated_ode {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    deriv^[2] (rotated ν) z = z * rotated ν z := by
  unfold rotated
  simpa only [add_zero] using
    airy_inhomogeneous_ode_rotation (f := airyAi) (c := 0)
      (fun z => by rw [airyAi_ode]; ring) hν z

def upper (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![airyAi z, -rotated (rot (-1)) z;
     deriv airyAi z, -deriv (rotated (rot (-1))) z]

def lower (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![airyAi z, rotated (rot 1) z;
     deriv airyAi z, deriv (rotated (rot 1)) z]

theorem upper_differentiable : Differentiable ℂ upper := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [upper]
  · exact differentiable_airyAi
  · exact (rotated_differentiable _).neg
  · exact differentiable_airyAi.deriv
  · exact (rotated_differentiable _).deriv.neg

theorem lower_differentiable : Differentiable ℂ lower := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [lower]
  · exact differentiable_airyAi
  · exact rotated_differentiable _
  · exact differentiable_airyAi.deriv
  · exact (rotated_differentiable _).deriv

theorem connection_deriv (z : ℂ) :
    deriv airyAi z + deriv (rotated (rot 1)) z +
      deriv (rotated (rot (-1))) z = 0 := by
  have he : (fun w : ℂ => airyAi w + rotated (rot 1) w + rotated (rot (-1)) w) =
      fun _ => 0 := funext airyAi_connection
  have hd := (((differentiable_airyAi z).hasDerivAt.add
    ((rotated_differentiable (rot 1)) z).hasDerivAt).add
    ((rotated_differentiable (rot (-1))) z).hasDerivAt)
  change HasDerivAt
    (fun w : ℂ => airyAi w + rotated (rot 1) w + rotated (rot (-1)) w) _ z at hd
  rw [he] at hd
  exact hd.unique (hasDerivAt_const z 0)

theorem jump (z : ℂ) : upper z = lower z * !![1, 1; 0, 1] := by
  have h0 := airyAi_connection z
  have h1 := connection_deriv z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp [rotated]
    linear_combination -h0
  · linear_combination -h1

theorem airy_zero_ne : airyAi 0 ≠ 0 := by
  rw [airyAi_zero]
  exact div_ne_zero (by simp) (Gamma_ne_zero_of_re_pos (by norm_num))

theorem airy_deriv_zero_ne : deriv airyAi 0 ≠ 0 := by
  rw [deriv_airyAi_zero]
  exact div_ne_zero (neg_ne_zero.mpr (by simp))
    (Gamma_ne_zero_of_re_pos (by norm_num))

theorem upper_isUnit (z : ℂ) : IsUnit (upper z) := by
  let ν := rot (-1)
  have hn3 : ν ^ 3 = 1 := rot_cube (by norm_num)
  have hn0 : ν ≠ 0 := by intro h; simp [h] at hn3
  have hn1 : ν ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [ν, rot] at hh
  have hw := wronskian_eq_of_airy_ode differentiable_airyAi
    (rotated_differentiable ν) airyAi_ode (rotated_ode hn3) z 0
  have hdet : (upper z).det = airyAi 0 * deriv airyAi 0 * (ν - ν ^ 2) := by
    simp only [rotated_deriv, rotated, mul_zero] at hw
    simp only [upper, Matrix.det_fin_two]
    rw [rotated_deriv]
    dsimp [rotated]
    change airyAi z * -(ν ^ 2 * deriv airyAi (ν * z)) -
      -(ν * airyAi (ν * z)) * deriv airyAi z = _
    linear_combination -hw
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero, hdet]
  apply mul_ne_zero (mul_ne_zero airy_zero_ne airy_deriv_zero_ne)
  have : ν - ν ^ 2 = ν * (1 - ν) := by ring
  rw [this]
  exact mul_ne_zero hn0 (sub_ne_zero.mpr (Ne.symm hn1))

def normalization : Matrix (Fin 2) (Fin 2) ℂ :=
  !![scale, I * scale; -scale, I * scale]

theorem scale_ne : scale ≠ 0 := by
  apply inv_ne_zero
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr Real.pi_pos).ne')

theorem normalization_isUnit : IsUnit normalization := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero]
  have he : normalization.det = 2 * I * scale ^ 2 := by
    simp [normalization, Matrix.det_fin_two]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero _ scale_ne)

end CatalanCore.Uniform.Decay.Machine.RH.AiryProof
