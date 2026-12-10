module
public import CatalanCore.Uniform.Content.Generic.HOL.Data
@[expose] public section
namespace CatalanCore.Uniform.Content.Generic.HOL
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- `p ↦` the Laurent expansion at `a` of the polynomial `p`: `taylor a p` as a Laurent series in `u = x - a`. -/
def locPoly (a : K) : K[X] →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp
    ((Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.taylorAlgHom a).toRingHom)

theorem locPoly_injective (a : K) : Function.Injective (locPoly a) := by
  intro p q h
  have h1 : ((Polynomial.taylor a p : K[X]) : PowerSeries K) = ((Polynomial.taylor a q : K[X]) : PowerSeries K) :=
    HahnSeries.ofPowerSeries_injective h
  exact Polynomial.taylor_injective a (Polynomial.coe_injective K h1)

/-- **The Laurent expansion at `a` as a ring homomorphism** `K(x) → K((u))`, `u = x - a`. -/
def locHom (a : K) : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom (locPoly a)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (locPoly_injective a))

theorem locHom_algebraMap (a : K) (p : K[X]) : locHom a (algebraMap K[X] (RatFunc K) p) = locPoly a p := by
  unfold locHom
  rw [← RatFunc.ofFractionRing_algebraMap]
  exact RatFunc.liftRingHom_ofFractionRing_algebraMap _ _ p

theorem locExp_eq_locHom (F : RatFunc K) (a : K) : locExp F a = locHom a F := by
  have h : F = algebraMap K[X] (RatFunc K) F.num / algebraMap K[X] (RatFunc K) F.denom :=
    (RatFunc.num_div_denom F).symm
  conv_rhs => rw [h]
  rw [map_div₀, locHom_algebraMap, locHom_algebraMap]
  rfl

/-- The Laurent coefficient of `(single k 1) * S` (`S` a power series) at `n`. -/
theorem coeff_single_mul_ofPS (k n : ℤ) (S : PowerSeries K) :
    ((HahnSeries.single k (1 : K)) * HahnSeries.ofPowerSeries ℤ K S).coeff n =
      if k ≤ n then S.coeff (n - k).toNat else 0 := by
  by_cases h : k ≤ n
  · rw [if_pos h]
    have e : n = (n - k) + k := by ring
    conv_lhs => rw [e]
    rw [HahnSeries.coeff_single_mul_add, one_mul]
    have := PowerSeries.coeff_coe S (n - k)
    simp only [show ¬ (n - k < 0) from by omega, if_false] at this
    rw [show (HahnSeries.ofPowerSeries ℤ K) S = (S : LaurentSeries K) from rfl, this,
      show (n - k).natAbs = (n - k).toNat by omega]
  · rw [if_neg h]
    have e : n = (n - k) + k := by ring
    conv_lhs => rw [e]
    rw [HahnSeries.coeff_single_mul_add, one_mul]
    have := PowerSeries.coeff_coe S (n - k)
    simp only [show (n - k < 0) from by omega, if_true] at this
    rw [show (HahnSeries.ofPowerSeries ℤ K) S = (S : LaurentSeries K) from rfl, this]

end
end CatalanCore.Uniform.Content.Generic.HOL
