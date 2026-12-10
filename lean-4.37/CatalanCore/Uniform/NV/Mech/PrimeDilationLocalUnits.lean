module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace CatalanCore.Uniform

theorem padicInt_isUnit_of_residue_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra h
  apply hx
  apply RingHom.mem_ker.mp
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact h

theorem padicInt_intCast_isUnit {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : IsUnit (n : ℤ_[p]) := by
  apply padicInt_isUnit_of_residue_ne_zero
  intro h
  exact hn ((CharP.intCast_eq_zero_iff (ZMod p) p n).mp (by simpa using h))

/-- Fixed nonzero rational coefficients lift to p-adic units away from
the primes dividing either their numerator or denominator. -/
theorem rational_map_eq_padicInt_unit {p : ℕ} [Fact p.Prime] (r : ℚ)
    (hnum : ¬ (p : ℤ) ∣ r.num) (hden : ¬ (p : ℤ) ∣ (r.den : ℤ)) :
    ∃ u : ℤ_[p]ˣ, algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) = algebraMap ℚ ℚ_[p] r := by
  let ψ := algebraMap ℤ_[p] ℚ_[p]
  let η := algebraMap ℚ ℚ_[p]
  have hN : IsUnit (r.num : ℤ_[p]) := padicInt_intCast_isUnit hnum
  have hD : IsUnit (r.den : ℤ_[p]) := by
    exact_mod_cast padicInt_intCast_isUnit (p := p) hden
  refine ⟨hN.unit * hD.unit⁻¹, ?_⟩
  have hnum' : ψ (hN.unit : ℤ_[p]) = η (r.num : ℚ) := by
    rw [hN.unit_spec, map_intCast, map_intCast]
  have hden' : ψ (hD.unit : ℤ_[p]) = η (r.den : ℚ) := by
    rw [hD.unit_spec, map_natCast, map_natCast]
  rw [Units.val_mul, map_mul, hnum']
  have he : ψ ((hD.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (η (r.den : ℚ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hden', ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [he, ← div_eq_mul_inv, ← map_div₀, Rat.num_div_den]

#print axioms rational_map_eq_padicInt_unit

end CatalanCore.Uniform
