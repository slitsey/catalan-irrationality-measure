module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Transforms

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Set

noncomputable def realRoot (u : ℝ) : ℝ := Real.sqrt (u ^ 2 - 1)
noncomputable def outerReal (u : ℝ) : ℝ := u + realRoot u
noncomputable def innerReal (u : ℝ) : ℝ := u - realRoot u

theorem realRoot_squared {u : ℝ} (hu : 1 < u) : realRoot u ^ 2 = u ^ 2 - 1 := by
  exact Real.sq_sqrt (by nlinarith)

theorem realRoot_pos {u : ℝ} (hu : 1 < u) : 0 < realRoot u :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem outerReal_innerReal {u : ℝ} (hu : 1 < u) : outerReal u * innerReal u = 1 := by
  have hh := realRoot_squared hu
  unfold outerReal innerReal
  nlinarith

theorem outerReal_gt_one {u : ℝ} (hu : 1 < u) : 1 < outerReal u := by
  unfold outerReal
  linarith [realRoot_pos hu]

theorem innerReal_mem {u : ℝ} (hu : 1 < u) : innerReal u ∈ Ioo (0 : ℝ) 1 := by
  have hs := realRoot_squared hu
  have hp := realRoot_pos hu
  unfold innerReal
  constructor <;> nlinarith

theorem tau_gt_one {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) : 1 < tau z := by
  have he : tau z - 1 = (z - 1) ^ 2 / (2 * z) := by
    unfold tau
    field_simp
    ring
  have hh : 0 < (z - 1) ^ 2 / (2 * z) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz1)) (by positivity)
  linarith

theorem realRoot_tau_outer {z : ℝ} (hz : 1 < z) : realRoot (tau z) = (z - z⁻¹) / 2 := by
  have hz0 : 0 < z := by linarith
  have he : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
  have hnonneg : 0 ≤ (z - z⁻¹) / 2 := by
    have hi := inv_pos.mpr hz0
    nlinarith
  have hsq : ((z - z⁻¹) / 2) ^ 2 = tau z ^ 2 - 1 := by unfold tau; nlinarith
  unfold realRoot
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg]

theorem realRoot_tau_inner {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    realRoot (tau z) = (z⁻¹ - z) / 2 := by
  have he : z * z⁻¹ = 1 := mul_inv_cancel₀ hz.1.ne'
  have hnonneg : 0 ≤ (z⁻¹ - z) / 2 := by
    have hi := inv_pos.mpr hz.1
    nlinarith [hz.1, hz.2]
  have hsq : ((z⁻¹ - z) / 2) ^ 2 = tau z ^ 2 - 1 := by unfold tau; nlinarith
  unfold realRoot
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg]

theorem outerReal_tau {z : ℝ} (hz : 1 < z) : outerReal (tau z) = z := by
  unfold outerReal
  rw [realRoot_tau_outer hz]
  unfold tau
  ring

theorem innerReal_tau {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : innerReal (tau z) = z := by
  unfold innerReal
  rw [realRoot_tau_inner hz]
  unfold tau
  ring

theorem tau_outerReal {u : ℝ} (hu : 1 < u) : tau (outerReal u) = u := by
  have hp := outerReal_innerReal hu
  have hn : outerReal u ≠ 0 := ne_of_gt (lt_trans zero_lt_one (outerReal_gt_one hu))
  have hi : (outerReal u)⁻¹ = innerReal u := by
    calc
      (outerReal u)⁻¹ = (outerReal u)⁻¹ * (outerReal u * innerReal u) := by rw [hp, mul_one]
      _ = innerReal u := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  unfold tau
  rw [hi]
  unfold outerReal innerReal
  ring

theorem tau_innerReal {u : ℝ} (hu : 1 < u) : tau (innerReal u) = u := by
  have hp := outerReal_innerReal hu
  have hn : innerReal u ≠ 0 := (innerReal_mem hu).1.ne'
  have hi : (innerReal u)⁻¹ = outerReal u := by
    calc
      (innerReal u)⁻¹ = (innerReal u)⁻¹ * (innerReal u * outerReal u) := by rw [mul_comm (innerReal u), hp, mul_one]
      _ = outerReal u := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  unfold tau
  rw [hi]
  unfold outerReal innerReal
  ring

#print axioms tau_outerReal
#print axioms tau_innerReal

end CatalanCore.Uniform.Decay.Machine.RH.Beta
