module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators

private theorem range_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]

theorem listPoly_coeffList (p : Polynomial ℚ) : listPoly p.coeffList.reverse = p := by
  by_cases hp : p = 0
  · simp [hp, listPoly]
  rw [Polynomial.coeffList_of_ne_zero hp, List.map_reverse, List.reverse_reverse]
  simp only [listPoly, List.length_map, List.length_range]
  rw [range_sum]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans p.as_sum_range_C_mul_X_pow.symm
  have hi' := Finset.mem_range.mp hi
  have he : ((List.range (p.natDegree + 1)).map p.coeff).getD i 0 = p.coeff i := by
    simp [List.getD_eq_getElem, hi']
  rw [he]

theorem present_eval (f : RatFun) : (present f).toRatFun = f := by
  simp only [RatFunL.toRatFun, present, listPoly_coeffList]
  exact RatFunc.num_div_denom f

end CatalanCore.Uniform.Decay.Machine.Lowner

