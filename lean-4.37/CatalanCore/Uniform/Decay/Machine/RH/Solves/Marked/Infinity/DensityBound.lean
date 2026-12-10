module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Orders
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.RootBound

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

theorem rowExponent_bound (p : Beta.Tuple) (a : Fin 2) (hg : 0 ≤ p.g)
    {w : ℂ} {K : ℝ} (hU : ‖1 + inverseRoot w‖ ≤ K)
    (hUi : ‖(1 + inverseRoot w)⁻¹‖ ≤ K) :
    ‖(1 + inverseRoot w) ^ rowExponent p a‖ ≤ K ^ p.g.toNat := by
  have hgg : (p.g.toNat : ℤ) = p.g := Int.toNat_of_nonneg hg
  fin_cases a
  · change ‖(1 + inverseRoot w) ^ (-p.g)‖ ≤ _
    rw [← hgg, _root_.zpow_neg, zpow_natCast, ← inv_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hUi _
  · change ‖(1 + inverseRoot w) ^ p.g‖ ≤ _
    rw [← hgg, zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hU _

theorem inverseCore_bound (p : Beta.Tuple) (a : Fin 2)
    (hm : 0 ≤ densityOrder p a) (hh : 0 ≤ p.h) (hg : 0 ≤ p.g)
    {w : ℂ} {T K : ℝ} (hw : ‖w‖ ≤ T)
    (hU : ‖1 + inverseRoot w‖ ≤ K) (hUi : ‖(1 + inverseRoot w)⁻¹‖ ≤ K)
    (hqi : ‖(inverseRoot w)⁻¹‖ ≤ K) :
    ‖inverseCore p (rowExponent p a) (rowDegree p a) w‖ ≤
      T ^ (densityOrder p a).toNat * (1 + T) ^ p.h.toNat * K ^ p.g.toNat * K := by
  have hT : 0 ≤ T := (norm_nonneg w).trans hw
  have hK : 0 ≤ K := (norm_nonneg _).trans hqi
  have hmPow : ‖w ^ densityOrder p a‖ ≤ T ^ (densityOrder p a).toNat := by
    rw [← Int.toNat_of_nonneg hm, zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  have hhPow : ‖(1 - w) ^ p.h‖ ≤ (1 + T) ^ p.h.toNat := by
    rw [← Int.toNat_of_nonneg hh, zpow_natCast, norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + T := by simpa only [norm_one] using add_le_add (le_refl 1) hw
  have hePow := rowExponent_bound p a hg hU hUi
  change ‖w ^ densityOrder p a * (1 - w) ^ p.h * (1 + inverseRoot w) ^ rowExponent p a /
    inverseRoot w‖ ≤ _
  rw [div_eq_mul_inv]
  simp only [norm_mul]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul hmPow hhPow (norm_nonneg _) (by positivity)) hePow
      (norm_nonneg _) (by positivity)) hqi (norm_nonneg _) (by positivity)

#print axioms inverseCore_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
