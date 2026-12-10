module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PowerRowBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ConstantRow

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Bornology

theorem tendsto_z₂_pow_self_ratio (n : ℕ) :
    Tendsto (fun z : ℂ => z₂ z ^ n / z ^ n) (cobounded ℂ) (𝓝 (2 ^ n)) := by
  simpa only [div_pow] using tendsto_z₂_ratio.pow n

theorem tendsto_z₁_pow_div_zero (n : ℕ) :
    Tendsto (fun z : ℂ => z₁ z ^ n / z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := (tendsto_z₁_zero.pow n).mul (tendsto_inv₀_cobounded.mono_left inf_le_left)
  simpa only [mul_zero, div_eq_mul_inv] using ht

theorem tendsto_z₂_inv_div_pow_zero (n : ℕ) :
    Tendsto (fun z : ℂ => z₂ z ^ (-1 : ℤ) / z ^ n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := tendsto_z₁_zero.mul ((tendsto_inv₀_cobounded.mono_left inf_le_left).pow n)
  simp only [zero_mul] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    change z₁ z * z⁻¹ ^ n = z₂ z ^ (-1 : ℤ) / z ^ n
    have heq : (z₂ z)⁻¹ = z₁ z := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact z₁_mul_z₂ z)
    rw [zpow_neg_one, heq, inv_pow, div_eq_mul_inv])

theorem tendsto_z₁_inv_div :
    Tendsto (fun z : ℂ => z₁ z ^ (-1 : ℤ) / z) (cobounded ℂ) (𝓝 2) := by
  have heq : (fun z : ℂ => z₁ z ^ (-1 : ℤ) / z) = fun z => z₂ z / z := by
    funext z
    rw [zpow_neg_one, inv_eq_of_mul_eq_one_right (z₁_mul_z₂ z)]
  rw [heq]
  exact tendsto_z₂_ratio

noncomputable def fullRow (p : Tuple) (t k A B C : ℂ) (x : Fin p.n → ℂ) : ℂ → Fin 4 → ℂ :=
  A • powerRow p t k (p.n : ℤ) + B • powerRow p t k (-1) + C • constantRow p + polynomialRow t k x

theorem fullRow_local {p : Tuple} (hp : p.Adm) (t k A B C : ℂ) (x : Fin p.n → ℂ) :
    IsLocalRow p t k (fullRow p t k A B C x) :=
  ((((powerRow_local hp t k (p.n : ℤ) (by omega) le_rfl).smul A).add
    ((powerRow_local hp t k (-1) le_rfl (by have hn := hp.1; omega)).smul B)).add
    ((constantRow_local hp t k).smul C)).add (polynomialRow_local hp t k x)

theorem fullRow_first_limit {p : Tuple} (hp : p.Adm) (t k A B C : ℂ) (x : Fin p.n → ℂ) :
    Tendsto (fun z => fullRow p t k A B C x z 0 / z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (A * 2 ^ p.n)) := by
  have ht := (((tendsto_z₂_pow_self_ratio p.n).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)).const_mul A).add
    ((tendsto_z₂_inv_div_pow_zero p.n).const_mul B)
  have hh := ht.add (tendsto_branchPolynomial_z₂_scaled_zero x)
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun z => by
    change (A * (z₂ z ^ p.n / z ^ p.n) + B * (z₂ z ^ (-1 : ℤ) / z ^ p.n)) +
      (branchPolynomial x).eval (z₂ z) / z ^ p.n = fullRow p t k A B C x z 0 / z ^ p.n
    simp only [fullRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerRow, constantRow,
      polynomialRow, Matrix.cons_val_zero, zpow_natCast]
    ring)

theorem fullRow_second_limit {p : Tuple} (hp : p.Adm) (t k A B C : ℂ) (x : Fin p.n → ℂ) :
    Tendsto (fun z => fullRow p t k A B C x z 1 / z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (B * 2)) := by
  have ht := ((tendsto_z₁_pow_div_zero p.n).const_mul A).add
    ((tendsto_z₁_inv_div.mono_left
      (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)).const_mul B)
  have hh := ht.add (tendsto_branchPolynomial_z₁_scaled_zero x)
  simp only [mul_zero, zero_add, add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun z => by
    change (A * (z₁ z ^ p.n / z) + B * (z₁ z ^ (-1 : ℤ) / z)) +
      (branchPolynomial x).eval (z₁ z) / z = fullRow p t k A B C x z 1 / z
    simp only [fullRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerRow, constantRow,
      polynomialRow, Matrix.cons_val_one, Matrix.cons_val_zero, zpow_natCast]
    ring)

theorem fullRow_third_limit {p : Tuple} (hp : p.Adm) (t k A B C : ℂ) (x : Fin p.n → ℂ) :
    Tendsto (fun z => fullRow p t k A B C x z 2)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 C) := by
  have ht := ((tendsto_rowCauchy_zero hp t k ((p.n : ℤ) - p.g) (by have hn := hp.1; omega) le_rfl).const_mul A).add
    ((tendsto_rowCauchy_zero hp t k (-1 - p.g) (by omega) (by have hn := hp.1; omega)).const_mul B)
  have hh := (ht.add_const C).add (tendsto_polynomialCauchy_zero hp t k x)
  simp only [mul_zero, add_zero, zero_add] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun z => by
    change (A * rowCauchy p t k ((p.n : ℤ) - p.g) z + B * rowCauchy p t k (-1 - p.g) z + C) +
      polynomialCauchy t k x z = fullRow p t k A B C x z 2
    simp [fullRow, powerRow, constantRow, polynomialRow])

#print axioms fullRow_local
#print axioms fullRow_first_limit
#print axioms fullRow_second_limit
#print axioms fullRow_third_limit

end CatalanCore.Uniform.Decay.Machine.RH.Beta
