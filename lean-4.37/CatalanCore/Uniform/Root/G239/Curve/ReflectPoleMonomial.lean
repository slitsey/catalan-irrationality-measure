module

public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantReflect

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

theorem reflect_pole_monomial {R : Type*} [CommRing R] (i j k : ℕ) :
    Polynomial.reflect (i+j+k) ((X : R[X])^i*(X-1)^j*(X+1)^k)=(1-X)^j*(1+X)^k := by
  have hx : (X : R[X]).natDegree≤1 := by compute_degree
  have hm : (X-1 : R[X]).natDegree≤1 := by compute_degree
  have hp : (X+1 : R[X]).natDegree≤1 := by compute_degree
  have hxi : ((X : R[X])^i).natDegree ≤ i := by
    simpa using Polynomial.natDegree_pow_le_of_le i hx
  have hmj : ((X-1 : R[X])^j).natDegree ≤ j := by
    simpa using Polynomial.natDegree_pow_le_of_le j hm
  have hpk : ((X+1 : R[X])^k).natDegree ≤ k := by
    simpa using Polynomial.natDegree_pow_le_of_le k hp
  have hmr : Polynomial.reflect j ((X-1 : R[X])^j)=(1-X)^j := by
    simpa only [one_mul,Polynomial.reflect_sub,Polynomial.reflect_one_X,
      Polynomial.reflect_one,pow_one] using reflect_power_weight (X-1 : R[X]) 1 j hm
  have hpr : Polynomial.reflect k ((X+1 : R[X])^k)=(1+X)^k := by
    simpa only [one_mul,Polynomial.reflect_add,Polynomial.reflect_one_X,
      Polynomial.reflect_one,pow_one] using reflect_power_weight (X+1 : R[X]) 1 k hp
  rw [Polynomial.reflect_mul _ _ (Polynomial.natDegree_mul_le_of_le hxi hmj) hpk,
    Polynomial.reflect_mul _ _ hxi hmj,hmr,hpr]
  simp

#print axioms reflect_pole_monomial

end CatalanCore.Uniform.Root.G239.Curve
