module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Coordinates
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period

theorem original_rows_zero {n k m : ℕ} (rows : List (Scalar n))
    (coordinates : Fin n → Scalar k) (hlen : rows.length=m) (x : Fin k → ℝ)
    (h : ∀i : Fin m,(substitute coordinates (rows.getD i.val (.const 0))).eval x=0) :
    ∀e∈rows,e.eval (fun j => (coordinates j).eval x)=0 := by
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
  let j : Fin m := ⟨i.val,by simpa only [← hlen] using i.isLt⟩
  have hh := h j
  change (substitute coordinates (rows.getD i.val (.const 0))).eval x=0 at hh
  rw [List.getD_eq_get rows (.const 0) i,hi,substitute_eval] at hh
  exact hh

#print axioms original_rows_zero
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
