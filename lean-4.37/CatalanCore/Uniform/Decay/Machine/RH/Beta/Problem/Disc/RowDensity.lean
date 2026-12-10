module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.RowPolynomial
public import CatalanMeasure.Parametric.CoefficientBounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex Polynomial CatalanMeasure.Parametric

theorem row_density_identity {P : Parameters} (hP : Admissible P) {j r : ℕ}
    (hj : 0 < j) (hr : r < P.n j) (c : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (rowP P j r).eval₂ (Int.castRingHom ℂ) z⁻¹ *
      z^(((P.b j+c:ℕ):ℤ)-1)*(1-z)^(P.q j)/root z =
    (-1:ℂ)^(P.h j)*(Chebyshev.T ℂ ((r:ℤ)-(P.g j:ℤ))).eval z *
      z^c*density (nominal P j) z := by
  have hC := C_pos hP hj
  have hp : z^(((P.b j+c:ℕ):ℤ)-1)/z^(P.C j-1+P.h j) =
      z^c*z^(-((P.C j:ℤ)-(P.b j:ℤ)+(P.h j:ℤ))) := by
    calc
      _ = z^((((P.b j+c:ℕ):ℤ)-1)-((P.C j-1+P.h j:ℕ):ℤ)) := by
        symm
        rw [zpow_sub₀ hz,zpow_natCast]
      _ = z^((c:ℤ)+(-((P.C j:ℤ)-(P.b j:ℤ)+(P.h j:ℤ)))) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ hz,zpow_natCast]
  have hd : density (nominal P j) z =
      (1-z)^(P.h j+P.q j)*z^(-((P.C j:ℤ)-(P.b j:ℤ)+(P.h j:ℤ)))/root z := by
    rw [density_eq_div_root]
    simp only [nominal,← Nat.cast_add,zpow_natCast]
  rw [rowP_inverse_eval (rowDistance_lt_C hP hj hr) hz]
  change ((-1:ℂ)^(P.h j)*(1-z)^(P.h j)/z^(P.C j-1+P.h j)*
    (Chebyshev.T ℂ ((r:ℤ)-(P.g j:ℤ))).eval z)*
      z^(((P.b j+c:ℕ):ℤ)-1)*(1-z)^(P.q j)/root z = _
  calc
    _ = (-1:ℂ)^(P.h j)*(Chebyshev.T ℂ ((r:ℤ)-(P.g j:ℤ))).eval z *
        (1-z)^(P.h j+P.q j)*(z^(((P.b j+c:ℕ):ℤ)-1)/z^(P.C j-1+P.h j))/root z := by
      rw [pow_add]
      ring
    _ = _ := by rw [hp,hd]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
