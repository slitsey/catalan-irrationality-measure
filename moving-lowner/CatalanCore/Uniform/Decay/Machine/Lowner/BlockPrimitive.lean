module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SimpleFractions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Frozen
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

theorem paired_simple_doublePrimitive {ι : Type*} [Fintype ι] (u v c : ι → ℚ) (z : ℂ) :
    (∑ j, algebraMap ℚ RatFun (c j) *
      ((RatFunc.X - algebraMap ℚ RatFun (u j))⁻¹ -
       (RatFunc.X - algebraMap ℚ RatFun (v j))⁻¹)).doublePrimitive z =
    ∑ j, (c j : ℂ) * (Gterm 1 (z - (u j : ℂ)) - Gterm 1 (z - (v j : ℂ))) := by
  classical
  have h := simpleSum_doublePrimitive (Finset.univ : Finset (ι × Bool))
    (fun p => if p.2 then u p.1 else v p.1)
    (fun p => if p.2 then c p.1 else -c p.1) z
  simpa [simpleSum, Fintype.sum_prod_type, mul_sub, sub_eq_add_neg, mul_add, mul_neg, add_comm] using h

theorem blockSecond_doublePrimitive (B : BlockCollection) (w : ℚ) (z : ℂ) :
    (blockSecond B w).doublePrimitive z =
    ∑ j : Fin B.n, ((-2 * w / (B.block j).d : ℚ) : ℂ) *
      (Gterm 1 (z - ((B.block j).u : ℂ)) - Gterm 1 (z - ((B.block j).v : ℂ))) := by
  exact paired_simple_doublePrimitive _ _ _ z

theorem threeBlocks_doublePrimitive (A B C : BlockCollection) (a b c : ℚ) (z : ℂ) :
    (blockSecond A a + blockSecond B b + blockSecond C c).doublePrimitive z =
    (blockSecond A a).doublePrimitive z + (blockSecond B b).doublePrimitive z +
      (blockSecond C c).doublePrimitive z := by
  let u : (Fin A.n ⊕ Fin B.n) ⊕ Fin C.n → ℚ := Sum.elim
    (Sum.elim (fun j => (A.block j).u) (fun j => (B.block j).u)) (fun j => (C.block j).u)
  let v : (Fin A.n ⊕ Fin B.n) ⊕ Fin C.n → ℚ := Sum.elim
    (Sum.elim (fun j => (A.block j).v) (fun j => (B.block j).v)) (fun j => (C.block j).v)
  let w : (Fin A.n ⊕ Fin B.n) ⊕ Fin C.n → ℚ := Sum.elim
    (Sum.elim (fun j => -2 * a / (A.block j).d) (fun j => -2 * b / (B.block j).d))
    (fun j => -2 * c / (C.block j).d)
  rw [blockSecond_doublePrimitive, blockSecond_doublePrimitive, blockSecond_doublePrimitive]
  simpa [u, v, w, blockSecond, Fintype.sum_sum_type] using paired_simple_doublePrimitive u v w z

theorem Gterm_one_re (t : ℝ) : (Gterm 1 (t : ℂ)).re = Lam t := by
  rw [Gterm_re_real]
  simp [GtermRe, Lam, Real.log_abs]

theorem blockSecond_re (B : BlockCollection) (w : ℚ) (pt : ℕ → ℝ) (x : ℝ) :
    ((blockSecond B w).doublePrimitive (x : ℂ)).re =
      2 * (frozenBlocks B w).potential pt (x : ℂ) := by
  rw [blockSecond_doublePrimitive]
  have hcre (q : ℚ) : (q : ℂ).re = (q : ℝ) := by norm_cast
  have hcim (q : ℚ) : (q : ℂ).im = 0 := by norm_cast
  simp only [Complex.re_sum, Complex.mul_re, Complex.sub_re, hcim, zero_mul,
    sub_zero, hcre]
  have hsub (a : ℚ) : (x : ℂ) - (a : ℂ) = ((x - (a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [hsub, Gterm_one_re]
  simp only [PiecewiseMeasure.potential, frozenBlocks, List.map_ofFn, List.sum_ofFn, Endpoint.val]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply, Endpoint.val]
  have hnorm (t : ℝ) : ‖(x : ℂ) - (t : ℂ)‖ = |x - t| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm]
  rw [integral_neg_log_abs]
  push_cast
  ring
end CatalanCore.Uniform.Decay.Machine.Lowner



