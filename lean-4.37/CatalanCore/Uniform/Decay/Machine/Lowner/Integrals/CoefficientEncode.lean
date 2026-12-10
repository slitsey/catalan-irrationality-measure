module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Polynomial

/-- The geometric polynomial map is evaluated outside the evaluator. This packs
its t-coefficients without expanding any geometry variable inside a Term list. -/
noncomputable def encode (L : Layout) (R B D : Polynomial ℂ) (i : Fin L.parameterCount) : ℝ :=
  let k := i.val/2
  let c := if k<L.radCount then R.coeff k else if k<L.radCount+L.numCount then
    B.coeff (k-L.radCount) else D.coeff (k-L.radCount-L.numCount)
  if i.val%2=0 then c.re else c.im

def polynomialBlock (R B D : Polynomial ℂ) : Block→Polynomial ℂ
  | .radicand => R
  | .numerator => B
  | .denominator => D

private theorem pair_div (a : ℕ) (imaginary : Bool) :
    (2*a+(if imaginary then 1 else 0))/2=a := by cases imaginary <;> simp <;> omega
private theorem pair_mod (a : ℕ) (imaginary : Bool) :
    (2*a+(if imaginary then 1 else 0))%2=(if imaginary then 1 else 0) := by cases imaginary <;> simp <;> omega

 theorem encode_index (L : Layout) (R B D : Polynomial ℂ) (b : Block) (k : Fin (L.count b)) (imaginary : Bool) :
    encode L R B D (L.index b k imaginary)=
      if imaginary then ((polynomialBlock R B D b).coeff k.val).im else ((polynomialBlock R B D b).coeff k.val).re := by
  unfold encode
  simp only [Layout.index,pair_div,pair_mod]
  have hk := k.isLt
  cases b <;> cases imaginary <;> simp only [Layout.count] at hk
  all_goals
    simp (disch := omega) [Layout.offset,polynomialBlock,hk]
  all_goals split_ifs <;> try omega
  all_goals congr 2 <;> omega

 theorem coefficient_encode (L : Layout) (R B D : Polynomial ℂ) (b : Block) (k : Fin (L.count b)) :
    coefficient (L.index b) (encode L R B D) k=(polynomialBlock R B D b).coeff k.val := by
  unfold coefficient
  rw [encode_index,encode_index]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  exact Complex.re_add_im _

 theorem blockValue_encode (L : Layout) (R B D : Polynomial ℂ) (b : Block)
    (hdegree : (polynomialBlock R B D b).natDegree<L.count b) (t : ℝ) :
    blockValue L b (encode L R B D) t=(polynomialBlock R B D b).eval (t : ℂ) := by
  unfold blockValue
  simp_rw [coefficient_encode]
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  rw [Polynomial.eval_eq_sum_range' hdegree]
  apply Finset.sum_bij (fun k _=>k.val)
  · intro k hk
    exact Finset.mem_range.mpr k.isLt
  · intro k hk l hl he
    exact Fin.ext he
  · intro i hi
    exact ⟨⟨i,Finset.mem_range.mp hi⟩,Finset.mem_univ _,rfl⟩
  · intro k hk
    rfl

 theorem encoded_integrand (L : Layout) (M : ℚ×ℚ) (K : ℚ) (R B D : Polynomial ℂ)
    (hR : R.natDegree<L.radCount) (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount)
    (y : ℝ→ℂ) (t : ℝ) :
    (descriptor L M K).integrand (encode L R B D) y t=
      B.eval (t : ℂ)/((K : ℂ)*D.eval (t : ℂ)*normalizer M*y t) := by
  rw [descriptor_integrand,blockValue_encode L R B D .numerator hB,
    blockValue_encode L R B D .denominator hD]
  simp only [polynomialBlock]

#print axioms blockValue_encode
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

