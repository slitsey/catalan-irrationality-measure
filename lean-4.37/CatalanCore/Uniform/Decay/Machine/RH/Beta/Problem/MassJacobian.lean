module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchDensity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

theorem complexTt_eq_inv {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0)
    (heq : 1 + z ^ 2 = 2 * u * z) : complexTt z = 1 / u := by
  unfold complexTt
  rw [heq]
  field_simp [hz, hu]

theorem analyticMass_jacobian {p : Tuple} (hC : 2 ≤ p.C.toNat) (e : ℤ) (w : ℂ)
    {z u q : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) (hq : q ≠ 0)
    (heq : 1 + z ^ 2 = 2 * u * z) :
    z / q * analyticMass p e w z =
      w * z ^ e * (1 - 1 / u) ^ p.h.toNat * (1 / u) ^ p.C.toNat / q := by
  have ht := complexTt_eq_inv hz hu heq
  have hj : z / q * (4 * z / (1 + z ^ 2) ^ 2) = (1 / u) ^ 2 / q := by
    rw [heq]
    field_simp [hz, hu, hq]
    <;> ring
  calc
    _ = (w * z ^ e * (1 - complexTt z) ^ p.h.toNat * complexTt z ^ (p.C.toNat - 2)) *
        (z / q * (4 * z / (1 + z ^ 2) ^ 2)) := by unfold analyticMass; ring
    _ = (w * z ^ e * (1 - 1 / u) ^ p.h.toNat * (1 / u) ^ (p.C.toNat - 2)) *
        ((1 / u) ^ 2 / q) := by rw [ht, hj]
    _ = w * z ^ e * (1 - 1 / u) ^ p.h.toNat *
        ((1 / u) ^ (p.C.toNat - 2) * (1 / u) ^ 2) / q := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hC]

theorem complexRoot_squared (u : ℂ) : complexRoot u ^ 2 = u ^ 2 - 1 :=
  LownerSheet.sqrt_square _

theorem branch_quadratic (u : ℂ) :
    (1 + (u + complexRoot u) ^ 2 = 2 * u * (u + complexRoot u)) ∧
    (1 + (u - complexRoot u) ^ 2 = 2 * u * (u - complexRoot u)) := by
  have hh := complexRoot_squared u
  constructor <;> linear_combination hh

theorem branchDensity_eq (p : Tuple) (hC : 2 ≤ p.C.toNat) (e : ℤ) (w₁ w₂ : ℂ)
    {u : ℂ} (hu : u ≠ 0) (hq : complexRoot u ≠ 0) :
    branchDensity p e w₁ w₂ u =
      (1 - 1 / u) ^ p.h.toNat * (1 / u) ^ p.C.toNat / complexRoot u *
        (w₁ * (u + complexRoot u) ^ e + w₂ * (u - complexRoot u) ^ e) := by
  have hp := branches_product (complexRoot_squared u)
  have ho : u + complexRoot u ≠ 0 := right_ne_zero_of_mul_eq_one hp
  have hi : u - complexRoot u ≠ 0 := left_ne_zero_of_mul_eq_one hp
  unfold branchDensity
  rw [analyticMass_jacobian hC e w₁ ho hu hq (branch_quadratic u).1,
    analyticMass_jacobian hC e w₂ hi hu hq (branch_quadratic u).2]
  ring

#print axioms branchDensity_eq

end CatalanCore.Uniform.Decay.Machine.RH.Beta
