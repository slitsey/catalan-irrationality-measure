module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensReduction
@[expose] public section
set_option autoImplicit false
open Matrix Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

theorem no_first_free {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    {x : ℝ} (hx : x ∈ Ioo C.cb 1) : (x : ℂ) ∉ D.left ∧ (x : ℂ) ∉ D.right := by
  constructor
  · intro hh
    exact Set.disjoint_left.mp hD.left_free (subset_closure hh) ⟨x,hx,rfl⟩
  · intro hh
    exact Set.disjoint_left.mp hD.right_free (subset_closure hh) ⟨x,⟨hx.1.le,hx.2.le⟩,rfl⟩

theorem lensSide_free_gap {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (I : Fin 9) (hI : I = 3 ∨ I = 5)
    {x : ℝ} (hx : x ∈ C.interval I) (upper : Bool) : lensSide P D j t k o I upper x = 1 := by
  have ho := C.order
  have hfree : x ∈ Ioo C.cb 1 := by
    rcases hI with rfl | rfl <;> change _ < x ∧ x < _ at hx <;>
      constructor <;> linarith [hx.1,hx.2,ho.2.2.2.1,ho.2.2.2.2.1,ho.2.2.2.2.2.1]
  obtain ⟨hl,hr⟩ := no_first_free C D hD hfree
  rcases hI with rfl | rfl <;> simp [lensSide,hl,hr]

theorem column_band_core {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 4)
    (ha : columnProduct (Beta.tuple P j o) x ≠ 0) :
    (lensSide P D j t k o 4 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
      lensSide P D j t k o 4 true x =
      (!![0,1,0,0; 1,0,0,0; 0,0,0,columnProduct (Beta.tuple P j o) x;
        0,0,-(columnProduct (Beta.tuple P j o) x)⁻¹,0] : Mat) := by
  have ho := C.order
  have h0 : 0 < x := lt_trans ho.2.2.2.1 hx.1
  have h1 : x < 1 := lt_trans hx.2 ho.2.2.2.2.2.1
  have hfree : x ∈ Ioo C.cb 1 := ⟨lt_trans ho.2.2.1 h0,h1⟩
  obtain ⟨hl,hr⟩ := no_first_free C D hD hfree
  rw [raw_jump_positive_inner _ _ _ h0.le h1]
  simp only [lensSide,hl,hr,ite_false,ite_true,zero_mul,mul_zero,Matrix.single_zero,add_zero,
    Matrix.one_mul,Bool.false_eq_true,show (4 : Fin 9) ≠ 1 by norm_num,show (4 : Fin 9) ≠ 7 by norm_num,
    one_mul,neg_mul,neg_one_mul]
  rw [elementary_inverse 3 2 (by norm_num)]
  exact opened_column_jump (columnProduct (Beta.tuple P j o) x) ha

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

