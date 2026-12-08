module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityDescriptor

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Polynomial Complex Set
open scoped BigOperators

/-- Homogenization along a polynomial compactified path. This coefficient map
is computed outside the evaluator, whose term lists stay linear. -/
noncomputable def homogeneousAlong (K : Polynomial ℂ) (d : ℕ) (Z D : Polynomial ℂ) : Polynomial ℂ :=
  ∑i∈Finset.range (d+1),C (K.coeff i)*Z^i*D^(d-i)

 theorem homogeneousAlong_eval (K : Polynomial ℂ) (d : ℕ) (Z D : Polynomial ℂ) (t : ℂ) :
    (homogeneousAlong K d Z D).eval t=
      ∑i∈Finset.range (d+1),K.coeff i*(Z.eval t)^i*(D.eval t)^(d-i) := by
  unfold homogeneousAlong
  change (Polynomial.evalRingHom t) (∑i∈Finset.range (d+1),C (K.coeff i)*Z^i*D^(d-i))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C]

 theorem homogeneousAlong_identity (K : Polynomial ℂ) (d : ℕ) (Z D : Polynomial ℂ)
    (hd : K.natDegree≤d) {t : ℂ} (hD : D.eval t≠0) :
    (homogeneousAlong K d Z D).eval t=(D.eval t)^d*K.eval (Z.eval t/D.eval t) := by
  rw [homogeneousAlong_eval,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤d := by have hh:=Finset.mem_range.mp hi; omega
  have hp : (D.eval t)^(d-i)*(D.eval t)^i=(D.eval t)^d := by
    rw [←pow_add,Nat.sub_add_cancel hi']
  rw [div_pow,←hp]
  field_simp [hD]
  <;> ring

namespace InfinityFactors
noncomputable def homogeneousNumerator (g : InfinityFactors) (m d : ℕ) (K : Polynomial ℂ) : Polynomial ℂ :=
  homogeneousAlong K d (g.compactNumPolynomial m) (compactDenPolynomial m)
noncomputable def phaseNumerator (g : InfinityFactors) (m d : ℕ) (K : Polynomial ℂ) : Polynomial ℂ :=
  C ((m : ℂ)*(m+1))*g.homogeneousNumerator m d K*(1-X)^(2*m-1)*FiniteFactors.endpointPolynomial m
noncomputable def levelNumerator (g : InfinityFactors) (m d : ℕ) (K : Polynomial ℂ) : Polynomial ℂ :=
  C ((m : ℂ)*(m+1))*g.homogeneousNumerator m d K*g.compactNumPolynomial m*(1-X)^(m-1)

 theorem phaseNumerator_eval (g : InfinityFactors) (m d : ℕ) (K : Polynomial ℂ) (t : ℝ) :
    (g.phaseNumerator m d K).eval (t : ℂ)=
      (m : ℂ)*(m+1)*(g.homogeneousNumerator m d K).eval (t : ℂ)*
        (1-(t : ℂ))^(2*m-1)*FiniteFactors.endpointFactor m t := by
  simp [phaseNumerator,FiniteFactors.endpointPolynomial_eval]
 theorem levelNumerator_eval (g : InfinityFactors) (m d : ℕ) (K : Polynomial ℂ) (t : ℝ) :
    (g.levelNumerator m d K).eval (t : ℂ)=
      (m : ℂ)*(m+1)*(g.homogeneousNumerator m d K).eval (t : ℂ)*g.compactNum m t*(1-(t : ℂ))^(m-1) := by
  simp [levelNumerator,compactNumPolynomial_eval]

#print axioms homogeneousAlong_identity
end InfinityFactors
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
