module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Density

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory

theorem one_sub_tt (z : ℝ) : 1 - tt z = (z - 1) ^ 2 / (1 + z ^ 2) := by
  unfold tt
  field_simp
  ring

theorem abs_tt_le_one (z : ℝ) : |tt z| ≤ 1 := by
  rw [abs_le]
  have hp : 0 < 1 + z ^ 2 := by positivity
  unfold tt
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (z + 1)]
  · apply (div_le_iff₀ hp).mpr
    nlinarith [sq_nonneg (z - 1)]

theorem one_sub_tt_mul_pos (z : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - tt z * s := by
  have ht : tt z ≤ 1 := (le_abs_self _).trans (abs_tt_le_one z)
  have hm := mul_le_mul_of_nonneg_right ht hs.1.le
  nlinarith [hs.2]

noncomputable def rowDensity (e : ℤ) (C h : ℕ) (z : ℝ) : ℝ :=
  z ^ e * (1 - tt z) ^ h * tt z ^ (C - 2) * (4 * |z| / (1 + z ^ 2) ^ 2)

theorem rowDensity_eq_power {e : ℤ} {C h : ℕ} (hC : 2 ≤ C)
    {z : ℝ} (hz : z ≠ 0) :
    rowDensity e C h z = (2 : ℝ) ^ C * (|z| * z ^ (e + (C : ℤ) - 2)) *
      (z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h) := by
  have hx : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hpow : z ^ e * z ^ (C - 2) = z ^ (e + (C : ℤ) - 2) := by
    rw [← zpow_natCast, ← zpow_add₀ hz]
    congr 1
    omega
  have hden : (1 + z ^ 2) ^ (C + h) =
      (1 + z ^ 2) ^ h * (1 + z ^ 2) ^ (C - 2) * (1 + z ^ 2) ^ 2 := by
    rw [show C + h = h + (C - 2) + 2 by omega]
    simp only [pow_add]
  have hcoef : (2 : ℝ) ^ C = (2 : ℝ) ^ (C - 2) * 4 := by
    calc
      (2 : ℝ) ^ C = (2 : ℝ) ^ (C - 2 + 2) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  unfold rowDensity
  rw [one_sub_tt, hden, ← hpow, hcoef]
  unfold tt
  simp only [div_pow, mul_pow, ← pow_mul]
  field_simp

theorem rowDensity_eq_rational {e : ℤ} {C h : ℕ} (hC : 2 ≤ C)
    (he : 0 ≤ e + (C : ℤ) - 2) {z : ℝ} (hz : z ≠ 0) :
    rowDensity e C h z = (2 : ℝ) ^ C * rationalDensity (e + (C : ℤ) - 2).toNat h (C - 1) z := by
  rw [rowDensity_eq_power hC hz]
  unfold rationalDensity
  rw [← zpow_natCast z (e + (C : ℤ) - 2).toNat, Int.toNat_of_nonneg he,
    show C - 1 + h + 1 = C + h by omega]
  ring

theorem integrable_rowDensity {e : ℤ} {C h : ℕ} (hC : 2 ≤ C)
    (he : 0 ≤ e + (C : ℤ) - 2) (he' : e ≤ (C : ℤ) - 1) :
    Integrable (rowDensity e C h) := by
  have hN : (((e + (C : ℤ) - 2).toNat : ℕ) : ℤ) = e + (C : ℤ) - 2 :=
    Int.toNat_of_nonneg he
  have hd : (e + (C : ℤ) - 2).toNat + 1 ≤ 2 * (C - 1) := by omega
  apply ((integrable_rationalDensity hd).const_mul ((2 : ℝ) ^ C)).congr
  apply ae_of_all
  intro z
  by_cases hz : z = 0
  · subst z
    simp [rowDensity, rationalDensity]
  · exact (rowDensity_eq_rational hC he hz).symm

#print axioms integrable_rowDensity

end CatalanCore.Uniform.Decay.Machine.RH.Beta
