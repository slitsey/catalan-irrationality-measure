module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.NegativeRootMatch

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

theorem natural_weight_powers {p : Tuple} (hp : p.Adm) (u : ℂ) :
    (1 - 1 / u) ^ p.h.toNat * (1 / u) ^ p.C.toNat = (1 - 1 / u) ^ p.h * u ^ (-p.C) := by
  have hh : (p.h.toNat : ℤ) = p.h := Int.toNat_of_nonneg (by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega)
  have hC : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg (by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega)
  rw [← zpow_natCast, hh, ← zpow_natCast, hC, one_div, inv_zpow, zpow_neg]

theorem branchDensity_eq_jumpFactor {p : Tuple} (hp : p.Adm) (e : ℤ) (w₁ w₂ : ℂ)
    {u : ℂ} (hu : u ≠ 0) (hs : sq u ≠ 0) (hq : complexRoot u = sq u) :
    branchDensity p e w₁ w₂ u = ((1 - 1 / u) ^ p.h * u ^ (-p.C) / sq u) *
      (w₁ * z₂ u ^ e + w₂ * z₁ u ^ e) := by
  have hC : 2 ≤ p.C.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  rw [branchDensity_eq p hC e w₁ w₂ hu (by rwa [hq])]
  rw [hq, natural_weight_powers hp]
  rfl

theorem negativeBranchDensity_eq_jumpFactor {p : Tuple} (hp : p.Adm) (e : ℤ)
    {u : ℂ} (hu : u ≠ 0) (hs : sq u ≠ 0) (hq : complexRoot (-u) = -sq u) :
    negativeBranchDensity p e u = ((1 - 1 / u) ^ p.h * u ^ (-p.C) / sq u) *
      ((-1 / 2 : ℂ) * z₂ u ^ e + (-1 / 2 : ℂ) * z₁ u ^ e) := by
  have hC : 2 ≤ p.C.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  have h₁ : -(-u + complexRoot (-u)) = z₂ u := by rw [hq]; unfold z₂; ring
  have h₂ : -(-u - complexRoot (-u)) = z₁ u := by rw [hq]; unfold z₁; ring
  have hc₁ : (-u + complexRoot (-u)) / complexRoot (-u) = z₂ u / sq u := by
    rw [hq]
    unfold z₂
    field_simp [hs]
    <;> ring
  have hc₂ : (-u - complexRoot (-u)) / complexRoot (-u) = z₁ u / sq u := by
    rw [hq]
    unfold z₁
    field_simp [hs]
    <;> ring
  have he₁ : 1 + z₂ u ^ 2 = 2 * u * z₂ u := by
    unfold z₂
    linear_combination sq_squared u
  have he₂ : 1 + z₁ u ^ 2 = 2 * u * z₁ u := by
    unfold z₁
    linear_combination sq_squared u
  unfold negativeBranchDensity branchIntegralDensity
  dsimp only
  rw [h₁, h₂, hc₁, hc₂,
    analyticMass_jacobian hC e (-1 / 2) (z₂_ne_zero _) hu hs he₁,
    analyticMass_jacobian hC e (-1 / 2) (z₁_ne_zero _) hu hs he₂]
  calc
    _ = ((1 - 1 / u) ^ p.h.toNat * (1 / u) ^ p.C.toNat / sq u) *
        ((-1 / 2 : ℂ) * z₂ u ^ e + (-1 / 2 : ℂ) * z₁ u ^ e) := by ring
    _ = _ := by rw [natural_weight_powers hp]

theorem root_power_shift (z : ℂ) (hz : z ≠ 0) (g : ℤ) (r : ℕ) :
    z ^ ((r : ℤ) - g) = z ^ (-g) * z ^ r := by
  rw [← zpow_natCast, ← zpow_add₀ hz]
  congr 1
  omega

#print axioms negativeBranchDensity_eq_jumpFactor

end CatalanCore.Uniform.Decay.Machine.RH.Beta
