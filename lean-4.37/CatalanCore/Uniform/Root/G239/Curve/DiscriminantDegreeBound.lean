module

public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantReflect

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

theorem quarticDiscriminant_degree_bound {R : Type*} [CommRing R]
    (A B C₁ D E : R[X]) (hA : A.natDegree≤7) (hB : B.natDegree≤6)
    (hC : C₁.natDegree≤5) (hD : D.natDegree≤4) (hE : E.natDegree≤3) :
    (quarticDiscriminant A B C₁ D E).natDegree≤30 := by
  have sub_bound {f g : R[X]} (hf : f.natDegree≤30) (hg : g.natDegree≤30) :
      (f-g).natDegree≤30 := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  have term0 : (256*A^3*E^3).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 256).le (Polynomial.natDegree_pow_le_of_le 3 hA)) (Polynomial.natDegree_pow_le_of_le 3 hE))
  have term1 : (192*A^2*B*D*E^2).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 192).le (Polynomial.natDegree_pow_le_of_le 2 hA)) hB) hD) (Polynomial.natDegree_pow_le_of_le 2 hE))
  have term2 : (128*A^2*C₁^2*E^2).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 128).le (Polynomial.natDegree_pow_le_of_le 2 hA)) (Polynomial.natDegree_pow_le_of_le 2 hC)) (Polynomial.natDegree_pow_le_of_le 2 hE))
  have term3 : (144*A^2*C₁*D^2*E).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 144).le (Polynomial.natDegree_pow_le_of_le 2 hA)) hC) (Polynomial.natDegree_pow_le_of_le 2 hD)) hE)
  have term4 : (27*A^2*D^4).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 27).le (Polynomial.natDegree_pow_le_of_le 2 hA)) (Polynomial.natDegree_pow_le_of_le 4 hD))
  have term5 : (144*A*B^2*C₁*E^2).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 144).le hA) (Polynomial.natDegree_pow_le_of_le 2 hB)) hC) (Polynomial.natDegree_pow_le_of_le 2 hE))
  have term6 : (6*A*B^2*D^2*E).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 6).le hA) (Polynomial.natDegree_pow_le_of_le 2 hB)) (Polynomial.natDegree_pow_le_of_le 2 hD)) hE)
  have term7 : (80*A*B*C₁^2*D*E).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 80).le hA) hB) (Polynomial.natDegree_pow_le_of_le 2 hC)) hD) hE)
  have term8 : (18*A*B*C₁*D^3).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 18).le hA) hB) hC) (Polynomial.natDegree_pow_le_of_le 3 hD))
  have term9 : (16*A*C₁^4*E).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 16).le hA) (Polynomial.natDegree_pow_le_of_le 4 hC)) hE)
  have term10 : (4*A*C₁^3*D^2).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 4).le hA) (Polynomial.natDegree_pow_le_of_le 3 hC)) (Polynomial.natDegree_pow_le_of_le 2 hD))
  have term11 : (27*B^4*E^2).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 27).le (Polynomial.natDegree_pow_le_of_le 4 hB)) (Polynomial.natDegree_pow_le_of_le 2 hE))
  have term12 : (18*B^3*C₁*D*E).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 18).le (Polynomial.natDegree_pow_le_of_le 3 hB)) hC) hD) hE)
  have term13 : (4*B^3*D^3).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 4).le (Polynomial.natDegree_pow_le_of_le 3 hB)) (Polynomial.natDegree_pow_le_of_le 3 hD))
  have term14 : (4*B^2*C₁^3*E).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_natCast 4).le (Polynomial.natDegree_pow_le_of_le 2 hB)) (Polynomial.natDegree_pow_le_of_le 3 hC)) hE)
  have term15 : (B^2*C₁^2*D^2).natDegree≤30 := (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_pow_le_of_le 2 hC)) (Polynomial.natDegree_pow_le_of_le 2 hD))
  unfold quarticDiscriminant
  exact (Polynomial.natDegree_add_le_of_degree_le (sub_bound (sub_bound (Polynomial.natDegree_add_le_of_degree_le (sub_bound (sub_bound (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_add_le_of_degree_le (sub_bound (sub_bound (Polynomial.natDegree_add_le_of_degree_le (sub_bound (Polynomial.natDegree_add_le_of_degree_le (sub_bound (sub_bound term0 term1) term2) term3) term4) term5) term6) term7) term8) term9) term10) term11) term12) term13) term14) term15)

theorem degree_le28_of_reflect_node {K : Type*} [Field K] (p : K[X])
    (hdegree : p.natDegree≤30) (h0 : (Polynomial.reflect 30 p).eval 0=0)
    (h1 : (Polynomial.reflect 30 p).derivative.eval 0=0) : p.natDegree≤28 := by
  have hc30 : p.coeff 30=0 := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,Polynomial.revAt_zero] using h0
  have hc29 : p.coeff 29=0 := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,
      Polynomial.coeff_reflect,Polynomial.revAt_le] using h1
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases h30 : 30<n
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegree h30)
  · have hn' : n=29 ∨ n=30 := by omega
    rcases hn' with rfl | rfl
    · exact hc29
    · exact hc30

#print axioms quarticDiscriminant_degree_bound
#print axioms degree_le28_of_reflect_node

end CatalanCore.Uniform.Root.G239.Curve
