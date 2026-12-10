module

public import CatalanCore.Uniform.Root.G239.Curve.NodeDomain

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeIm_integer_checked :
    (11 : ℤ)*nodeListScale < 20*(nodeListCentre[7]!-5*nodeListDelta) := by
  decide +kernel

theorem nodeImaginary_lower (t : ℝ) (x : Fin 9 → ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ))
    (hx : x∈nodeIntegerCertificate.carrier) : (11/20 : ℝ)<x 6 := by
  have h := nodePacked_deviation t x ht hx (7 : Fin 10)
  have hw : nodeWeight (7 : Fin 10)=5 := by rfl
  rw [hw,Nat.cast_ofNat,Real.norm_eq_abs] at h
  change |x 6-(nodeListCentre[7]! : ℝ)/(nodeListScale : ℝ)|≤
    5*((nodeListDelta : ℝ)/(nodeListScale : ℝ)) at h
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast nodeScale_pos
  have hi : (11 : ℝ)*(nodeListScale : ℝ) <
      20*((nodeListCentre[7]! : ℝ)-5*(nodeListDelta : ℝ)) := by
    exact_mod_cast nodeIm_integer_checked
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat] at hi
  have hl : (11/20 : ℝ)<(nodeListCentre[7]! : ℝ)/(nodeListScale : ℝ)-
      5*((nodeListDelta : ℝ)/(nodeListScale : ℝ)) := by
    rw [← mul_div_assoc,← sub_div]
    apply (lt_div_iff₀ hs).mpr
    linarith
  linarith [(abs_le.mp h).1]

#print axioms nodeIm_integer_checked
#print axioms nodeImaginary_lower

end CatalanCore.Uniform.Root.G239.Curve
