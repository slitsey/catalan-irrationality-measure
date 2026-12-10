module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.LoopLabels
open scoped BigOperators

theorem ordered_four_labels (r : Fin 4 → ℝ) (a b c : ℝ)
    (h23 : r 2<r 3) (h31 : r 3<r 1) (h10 : r 1<r 0)
    (ha : ∃ i,a=r i) (hb : ∃ i,b=r i) (hc : ∃ i,c=r i)
    (hab : b<a) (hbc : c<b) (hc0 : 0<c) (hsum : (∑ i,r i)<a) :
    a=r 0 ∧ b=r 1 ∧ c=r 3 := by
  rcases ha with ⟨i,rfl⟩
  rcases hb with ⟨j,rfl⟩
  rcases hc with ⟨k,rfl⟩
  simp only [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> exfalso <;> linarith

#print axioms ordered_four_labels
end CatalanCore.Uniform.Root.G239.Curve.LoopLabels
