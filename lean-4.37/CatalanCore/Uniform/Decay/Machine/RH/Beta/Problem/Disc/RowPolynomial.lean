module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Density
public import CatalanMeasure.Parametric.RowFrobenius

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex Polynomial CatalanMeasure.Parametric

theorem rowP_inverse_eval {P : Parameters} {j r : ℕ}
    (hd : rowDistance P j r < P.C j) {z : ℂ} (hz : z ≠ 0) :
    (rowP P j r).eval₂ (Int.castRingHom ℂ) z⁻¹ =
      (-1:ℂ)^(P.h j)*(1-z)^(P.h j)/z^(P.C j-1+P.h j)*
        (Chebyshev.T ℂ (rowOffset P j r)).eval z := by
  rw [rowP_eval₂_of_distance_lt _ hd (inv_ne_zero hz), inv_inv]
  have ht : (Chebyshev.T ℤ (rowDistance P j r:ℤ)).eval₂ (Int.castRingHom ℂ) z =
      (Chebyshev.T ℂ (rowOffset P j r)).eval z := by
    rw [eval₂_eq_eval_map,Chebyshev.map_T]
    simp only [rowDistance,Chebyshev.T_natAbs]
  rw [ht]
  have he : (1-z⁻¹) = (-1:ℂ)*(1-z)/z := by field_simp; ring
  rw [he,div_pow,mul_pow,inv_pow,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
