module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.DoubleFiber
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Polynomial Finset

theorem repeated_fiber_derivative {p : ℂ[X]} {L : ℂ} (hL : L ≠ 0) (v : Fin 4 → ℂ)
    (hf : p=C L*∏ k : Fin 4, (X-C (v k))) (i j : Fin 4) (hij : i ≠ j) (he : v i=v j) :
    p.derivative.IsRoot (v i) := by
  classical
  have hp : p ≠ 0 := by
    rw [hf]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hL)
      (Finset.prod_ne_zero_iff.mpr (fun k hk => X_sub_C_ne_zero (v k)))
  have hcount : p.rootMultiplicity (v i)=(Finset.univ.filter (fun k => v k=v i)).card := by
    rw [← count_roots,hf,roots_C_mul _ hL,linear_product_root_count]
  have hsub : ({i,j} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k => v k=v i) := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and,he]
  have hcard : 2 ≤ (Finset.univ.filter (fun k => v k=v i)).card := by
    simpa [hij] using Finset.card_le_card hsub
  exact ((one_lt_rootMultiplicity_iff_isRoot hp).mp (by rw [hcount]; omega)).2

#print axioms repeated_fiber_derivative
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
