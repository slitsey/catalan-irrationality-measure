module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Geometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Complex Set
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def cutRoot (J : ℝ) (ell z : ℂ) : ℂ :=
  Complex.sqrt (z - (J : ℂ)) * Complex.exp (-ell / 2)
noncomputable def inverseSheet (ξ η : ℝ) (z r : ℂ) : ℂ := (z - ξ + r) / η

theorem sqrt_square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simpa only [Complex.sqrt, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow z (n := 2) (by decide)

/-- The arc exponential identity gives the desired cut square root algebraically. -/
theorem cutRoot_square {a z ell : ℂ} {J : ℝ} (ha : a ≠ z) (hJ : (J : ℂ) ≠ z)
    (he : Complex.exp ell = ((J : ℂ) - z) / (a - z)) :
    cutRoot J ell z ^ 2 = z - a := by
  have hp : Complex.exp (-ell / 2) ^ 2 = Complex.exp (-ell) := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  rw [cutRoot, mul_pow, sqrt_square, hp, Complex.exp_neg, he]
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hJ]
  <;> ring

/-- The lower-tip principal root completes the quadratic discriminant. -/
theorem discriminant_square {ξ η : ℝ} {z q : ℂ}
    (hq : q^2 = z - ((ξ : ℂ) + (η : ℂ)*I)) :
    (q * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))^2 =
      (z - (ξ : ℂ))^2 + (η : ℂ)^2 := by
  rw [mul_pow, sqrt_square, hq]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination -(η : ℂ)^2 * Complex.I_sq

/-- Opposite discriminant roots give the deck-related inverse branches. -/
theorem inverseSheet_product {ξ η : ℝ} (hη : η ≠ 0) {z r : ℂ}
    (hr : r^2 = (z - (ξ : ℂ))^2 + (η : ℂ)^2) :
    inverseSheet ξ η z r * inverseSheet ξ η z (-r) = -1 := by
  have he : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  unfold inverseSheet
  field_simp
  linear_combination -hr

theorem inverseSheet_ne_zero {ξ η : ℝ} (hη : η ≠ 0) {z r : ℂ}
    (hr : r^2 = (z - (ξ : ℂ))^2 + (η : ℂ)^2) : inverseSheet ξ η z r ≠ 0 := by
  intro h
  have he := inverseSheet_product hη hr
  rw [h, zero_mul] at he
  norm_num at he

theorem inverseSheet_deck {ξ η : ℝ} (hη : η ≠ 0) {z r : ℂ}
    (hr : r^2 = (z - (ξ : ℂ))^2 + (η : ℂ)^2) :
    inverseSheet ξ η z (-r) = deck (inverseSheet ξ η z r) := by
  have he := inverseSheet_product hη hr
  unfold deck
  apply (mul_left_cancel₀ (inverseSheet_ne_zero hη hr))
  rw [he]
  simp [inverseSheet_ne_zero hη hr]

theorem projection_inverseSheet {ξ η : ℝ} (hη : η ≠ 0) {z r : ℂ}
    (hr : r^2 = (z - (ξ : ℂ))^2 + (η : ℂ)^2) :
    projection ξ η (inverseSheet ξ η z r) = z := by
  have hd := inverseSheet_deck hη hr
  have hi : (inverseSheet ξ η z r)⁻¹ = -inverseSheet ξ η z (-r) := by
    simpa only [deck, neg_neg] using congrArg Neg.neg hd.symm
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  rw [projection, hi]
  unfold inverseSheet
  push_cast
  field_simp [hηc]
  <;> ring

theorem inverseSheet_upper {ξ η : ℝ} (hη : 0 < η) {z r : ℂ} (hz : 0 < z.im)
    (hr : r^2 = (z - (ξ : ℂ))^2 + (η : ℂ)^2) :
    0 < (inverseSheet ξ η z r).im := by
  have he := congrArg Complex.im (projection_inverseSheet hη.ne' hr)
  rw [projection_im] at he
  by_contra hn
  have hn' : (inverseSheet ξ η z r).im ≤ 0 := le_of_not_gt hn
  have hd : (inverseSheet ξ η z r).im / normSq (inverseSheet ξ η z r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hn' (Complex.normSq_nonneg _)
  have hm := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ η / 2) (add_nonpos hn' hd)
  linarith

/-- A Plemelj jump of 2πi reverses the selected square root. -/
theorem cutRoot_opposite {J : ℝ} {z ep em : ℂ}
    (he : ep - em = 2 * (Real.pi : ℂ) * I) : cutRoot J ep z = -cutRoot J em z := by
  have hp : -ep / 2 = -em / 2 - (Real.pi : ℂ) * I := by linear_combination -he / 2
  rw [cutRoot, cutRoot, hp, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.cutRoot_square
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.inverseSheet_upper
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.cutRoot_opposite
