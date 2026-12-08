module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.PhysicalValue
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box Polynomial
open scoped BigOperators

theorem physicalKernel_degree {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hh : ∀p∈B.geometry.heads,0<p.2) :
    ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).natDegree≤B.geometry.kernelDegree := by
  let A := B.algebra lo hi x hx hr ha
  have hk := (Polynomial.natDegree_map_le (f:=algebraMap ℝ ℂ) (p:=canceledCritical (B.family.data x))).trans
    (canceledCritical_natDegree (B.family.data x) A.admissible A.N_degree A.discriminant_degree)
  change _≤InfinityFactors.numeratorOrder (B.family.data x) at hk
  rw [kernel_order B.agreement x A.admissible hh] at hk
  exact hk

theorem compose_coefficient_list (P : Polynomial ℂ) (degree : ℕ) (hd : P.natDegree≤degree) (z : ℂ) :
    let cs := List.ofFn (fun j : Fin (degree+1) => P.coeff j.val)
    ((cs.zipIdx).map (fun p => p.1*z^p.2*(1:ℂ)^(cs.length-1-p.2))).sum=P.eval z := by
  dsimp only
  simp only [one_pow,mul_one]
  rw [sum_zipIdx_ofFn (fun j : Fin (degree+1) => P.coeff j.val) (fun j c => c*z^j)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i*z^i) (degree+1)]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) z).symm

#print axioms physicalKernel_degree
#print axioms compose_coefficient_list
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
