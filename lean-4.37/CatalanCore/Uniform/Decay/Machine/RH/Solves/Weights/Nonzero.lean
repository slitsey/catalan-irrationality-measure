module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set CatalanMeasure.Parametric

theorem intervalSq_squared (I : Fin 9) (z : ℂ) : intervalSq I z ^ 2 = z ^ 2 - 1 := by
  have h (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = a := by
    simpa only [one_div] using Complex.cpow_ofNat_inv_pow a 2
  unfold intervalSq
  split_ifs
  · rw [mul_pow, mul_pow, Complex.I_sq, h, h]
    ring
  · exact Beta.sq_squared z

theorem interval_roots_mul (I : Fin 9) (z : ℂ) :
    (z + intervalSq I z) * (z - intervalSq I z) = 1 := by
  linear_combination -(intervalSq_squared I z)

theorem one_sub_inv_ne_zero {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) : 1 - 1 / z ≠ 0 := by
  have heq : 1 - 1 / z = (z - 1) / z := by field_simp
  rw [heq]
  exact div_ne_zero (sub_ne_zero.mpr hz1) hz

theorem offsetRow_ne_zero (P : Parameters) (o : Offset P) (a : Fin 2) {z : ℂ}
    (hz : z ≠ 0) (hz1 : z ≠ 1) : offsetRow P o a z ≠ 0 := by
  unfold offsetRow
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply zpow_ne_zero
      split_ifs
      · exact Beta.z₂_ne_zero z
      · exact Beta.z₁_ne_zero z
    · exact zpow_ne_zero _ (one_sub_inv_ne_zero hz hz1)
  · exact zpow_ne_zero _ hz

theorem intervalOffsetRow_ne_zero (P : Parameters) (o : Offset P) (I : Fin 9)
    (a : Fin 2) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) : intervalOffsetRow P o I a z ≠ 0 := by
  unfold intervalOffsetRow
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply zpow_ne_zero
      split_ifs
      · exact left_ne_zero_of_mul_eq_one (interval_roots_mul I z)
      · exact right_ne_zero_of_mul_eq_one (interval_roots_mul I z)
    · exact zpow_ne_zero _ (one_sub_inv_ne_zero hz hz1)
  · exact zpow_ne_zero _ hz

theorem offsetColumn_ne_zero (P : Parameters) (o : Offset P) {z : ℂ}
    (hz : z ≠ 0) (hz1 : z ≠ 1) : offsetColumn P o z ≠ 0 := by
  apply mul_ne_zero (zpow_ne_zero _ hz)
  exact zpow_ne_zero _ (sub_ne_zero.mpr hz1.symm)

theorem sq_ne_zero {z : ℂ} (hz1 : z ≠ 1) (hzn : z ≠ -1) : Beta.sq z ≠ 0 := by
  intro hs
  have hpoly : z ^ 2 - 1 = 0 := by rw [← Beta.sq_squared, hs]; norm_num
  have hm : (z - 1) * (z + 1) = 0 := by linear_combination hpoly
  rcases mul_eq_zero.mp hm with h | h
  · exact hz1 (sub_eq_zero.mp h)
  · apply hzn
    linear_combination h

theorem sign_ne_zero (P : Parameters) (o : Offset P) (parity : Fin 2) : sign P o parity ≠ 0 :=
  zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)

theorem leftWeight_ne_zero (P : Parameters) (o : Offset P) (parity : Fin 2) {z : ℂ}
    (hz1 : z ≠ 1) (hzn : z ≠ -1) : leftWeight P o parity z ≠ 0 := by
  apply div_ne_zero _ (sq_ne_zero hz1 hzn)
  apply mul_ne_zero _ (sign_ne_zero P o parity)
  exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)

theorem rightWeight_ne_zero {t z : ℂ} (ht : t ≠ 0) (hz1 : z ≠ 1) (hzn : z ≠ -1) :
    rightWeight t z ≠ 0 := by
  apply div_ne_zero
  · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)) ht
  · exact mul_ne_zero (by norm_num) (sq_ne_zero hz1 hzn)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

