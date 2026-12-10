module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExactColumn
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem outer_single_column {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (v : ℂ) :
    outerSide C j false x * single 2 3 v * (outerSide C j true x)⁻¹ =
      single 2 3 (Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x))*v) := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  have hh := sandwich_single d e (outerSide_entry_ne_zero C j true x) 2 3 v
  rw [hd,he] at hh
  simpa only [d,e,outer_column_entry] using hh

theorem free_gap_error {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (I : Fin 9) (hI : I = 3 ∨ I = 5)
    {x : ℝ} (hx : x ∈ C.interval I) :
    jump C D j t k o I x-model P C j t o I x =
      if 0 ≤ x then single 2 3 (Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x))*columnProduct (Beta.tuple P j o) x) else 0 := by
  have ho := C.order
  have hm : -1 < x := by
    rcases hI with rfl | rfl <;> change _ < x ∧ x < _ at hx <;> linarith [hx.1,ho.2.1,ho.2.2.2.1,ho.2.2.2.2.1]
  have h1 : x < 1 := by
    rcases hI with rfl | rfl <;> change _ < x ∧ x < _ at hx <;> linarith [hx.2,ho.2.2.2.2.1,ho.2.2.2.2.2.1]
  have hl := lensSide_free_gap C D hD j t k o I hI hx false
  have hu := lensSide_free_gap C D hD j t k o I hI hx true
  simp only [jump,hl,hu,inv_one,Matrix.mul_one]
  by_cases h0 : 0 ≤ x
  · rw [raw_jump_positive_inner _ _ _ h0 h1]
    simp only [h0,ite_true,Matrix.mul_add,Matrix.add_mul]
    rw [free_gap_normalization C j t o I hI hx,outer_single_column]
    abel
  · rw [raw_jump_negative_inner _ _ _ hm (lt_of_not_ge h0)]
    simp only [h0,ite_false,Matrix.one_mul]
    rw [free_gap_normalization C j t o I hI hx,sub_self]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

