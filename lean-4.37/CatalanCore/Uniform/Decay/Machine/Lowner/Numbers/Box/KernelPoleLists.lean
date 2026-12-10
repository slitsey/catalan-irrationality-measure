module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelPoleAlgebra
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelAux
open SolveAux Polynomial Complex DivisionLists
open scoped BigOperators
 def simpleSet (f : GeometryFormat) : Finset ℚ := f.simpleHeads.toFinset
 theorem simpleSet_zero (f : GeometryFormat) : 0∈simpleSet f := by simp [simpleSet,GeometryFormat.simpleHeads]
 theorem simpleSet_head (f : GeometryFormat) (h : ℚ×ℕ) (hh : h∈f.heads) : h.1∈simpleSet f := by
  simp only [simpleSet,List.mem_toFinset,GeometryFormat.simpleHeads,List.mem_dedup,List.mem_cons,List.mem_map]
  exact Or.inr ⟨h,hh,rfl⟩
 theorem rationalPolynomial_simplePole (f : GeometryFormat) :
    rationalPolynomial f.simplePole=simpleProduct (simpleSet f) := by
  rw [GeometryFormat.simplePole,rationalPolynomial_fold]
  have he := List.prod_toFinset (fun b : ℚ=>X-C (b : ℂ)) (List.nodup_dedup (0::f.heads.map Prod.fst))
  simpa [rationalPolynomial,ofCoeffList_cons,simpleProduct,simpleSet,GeometryFormat.simpleHeads] using he.symm
 theorem rationalPolynomial_removed (f : GeometryFormat) (b : ℚ) :
    rationalPolynomial ((f.simpleHeads.filter (fun c=>decide (c≠b))).foldl
      (fun p c=>RationalPolynomial.mul p [-c,1]) [1])=removedProduct (simpleSet f) b := by
  rw [rationalPolynomial_fold]
  have he := List.prod_toFinset (fun c : ℚ=>X-C (c : ℂ))
    ((List.nodup_dedup (0::f.heads.map Prod.fst)).filter (fun c=>decide (c≠b)))
  have hs : (f.simpleHeads.filter (fun c=>decide (c≠b))).toFinset=(simpleSet f).erase b := by
    ext c
    simp [simpleSet,List.mem_filter,Finset.mem_erase,ne_comm,and_comm]
  change (∏c∈(f.simpleHeads.filter (fun c=>decide (c≠b))).toFinset,(X-C (c : ℂ)))=
    ((f.simpleHeads.filter (fun c=>decide (c≠b))).map (fun c : ℚ=>X-C (c : ℂ))).prod at he
  rw [hs] at he
  simpa [rationalPolynomial,ofCoeffList_cons,removedProduct] using he.symm
 theorem rationalPolynomial_log_fold (f : GeometryFormat) (bs : List ℚ) (p : List ℚ) :
    rationalPolynomial (bs.foldl (fun out b=>RationalPolynomial.add out
      (RationalPolynomial.scale (f.multiplicityAt b)
        ((f.simpleHeads.filter (fun c=>decide (c≠b))).foldl (fun p c=>RationalPolynomial.mul p [-c,1]) [1]))) p)=
    rationalPolynomial p+(bs.map (fun b=>C (f.multiplicityAt b : ℂ)*removedProduct (simpleSet f) b)).sum := by
  induction bs generalizing p with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih,rationalPolynomial_add,rationalPolynomial_scale,rationalPolynomial_removed]
    simp only [List.map_cons,List.sum_cons]
    push_cast
    ring
 theorem rationalPolynomial_logarithmic (f : GeometryFormat) :
    rationalPolynomial f.logarithmicNumerator=weightedRemoved (simpleSet f) f.heads := by
  rw [GeometryFormat.logarithmicNumerator,rationalPolynomial_log_fold]
  simp only [rationalPolynomial,List.map_nil,ofCoeffList_nil,zero_add]
  have hnd : f.simpleHeads.Nodup := List.nodup_dedup _
  rw [←List.sum_toFinset (fun b : ℚ=>C (f.multiplicityAt b : ℂ)*removedProduct (simpleSet f) b) hnd]
  exact poleWeight_sum (simpleSet f) (simpleSet_zero f) f.heads (simpleSet_head f)
 theorem rationalPolynomial_polePolynomial (f : GeometryFormat) :
    rationalPolynomial f.polePolynomial=X*headProduct f.heads := by
  apply Polynomial.funext
  intro z
  rw [rationalPolynomial_eval,GeometryFormat.polePolynomial,rational_pole_fold_value]
  simp [headProduct,RationalPolynomial.evalComplex,Polynomial.eval_list_prod,List.map_map,Function.comp_def]
 theorem rationalPolynomial_log_identity (f : GeometryFormat) :
    rationalPolynomial f.logarithmicNumerator*rationalPolynomial f.polePolynomial=
      rationalPolynomial f.simplePole*(rationalPolynomial f.polePolynomial).derivative := by
  rw [rationalPolynomial_logarithmic,rationalPolynomial_polePolynomial,rationalPolynomial_simplePole]
  exact weighted_pole_identity _ (simpleSet_zero f) _ (simpleSet_head f)
#print axioms rationalPolynomial_log_identity
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelAux
