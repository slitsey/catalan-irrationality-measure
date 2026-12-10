module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CatalanCore.Uniform

open Polynomial

/-- A nonzero integer controls all exceptional squarefree reductions of
a separable monic integral seed support. The certificate uses an integral
Bézout identity, so the derivative may drop degree after reduction. -/
theorem exists_good_support_reduction (f : ℤ[X]) (hm : f.Monic)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ d →
      Squarefree (f.map (Int.castRingHom (ZMod p))) := by
  by_cases h0 : f.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hm h0
    exact ⟨1, one_ne_zero, fun _ _ _ => by simp⟩
  let η := Int.castRingHom ℚ
  let d := f.resultant f.derivative f.natDegree f.derivative.natDegree
  have hη : Function.Injective η := Int.cast_injective
  have hd : d ≠ 0 := by
    have hR := resultant_ne_zero (f.map η) ((f.map η).derivative) hsep
    simp only [derivative_map, natDegree_map_eq_of_injective hη, resultant_map_map] at hR
    intro hd
    have he := resultant_map_map f f.derivative f.natDegree f.derivative.natDegree η
    rw [← derivative_map] at he
    change _ = η d at he
    exact hR (he.trans (by rw [hd, map_zero]))
  obtain ⟨g, h, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl h0)
  change f * g + f.derivative * h = C d at he
  refine ⟨d, hd, fun p prime hp => ?_⟩
  letI : Fact p.Prime := prime
  let μ := Int.castRingHom (ZMod p)
  have hunit : μ d ≠ 0 := fun h => hp ((CharP.intCast_eq_zero_iff (ZMod p) p d).mp h)
  have hRed := congrArg (mapRingHom μ) he
  simp only [map_add, map_mul, coe_mapRingHom, map_C, ← derivative_map] at hRed
  change _ = C (μ d) at hRed
  apply Separable.squarefree
  apply (separable_def' _).2
  refine ⟨C (μ d)⁻¹ * g.map μ, C (μ d)⁻¹ * h.map μ, ?_⟩
  calc
    _ = C (μ d)⁻¹ * ((f.map μ) * (g.map μ) + ((f.map μ).derivative) * (h.map μ)) := by ring
    _ = 1 := by
      rw [hRed, ← map_mul]
      have hc : (μ d)⁻¹ * μ d = 1 := inv_mul_cancel₀ hunit
      exact (congrArg (C : ZMod p →+* (ZMod p)[X]) hc).trans (map_one _)

#print axioms exists_good_support_reduction

end CatalanCore.Uniform
