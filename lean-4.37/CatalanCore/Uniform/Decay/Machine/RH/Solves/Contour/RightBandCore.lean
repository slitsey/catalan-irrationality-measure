module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandCore
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 800000 in
theorem right_band_core {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 7)
    (ha : rawRowWeight (Beta.tuple P j o) t true x ≠ 0) :
    (lensSide P D j t k o 7 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
      lensSide P D j t k o 7 true x = rowSwap (rawRowWeight (Beta.tuple P j o) t true x) := by
  have hxright : (x : ℂ) ∈ D.right := hD.rowRight_in_first ((hD.rowRight_trace x).mpr ⟨hx.1.le,hx.2.le⟩)
  have hxleft : (x : ℂ) ∉ D.left := by
    intro hh
    exact Set.disjoint_left.mp hD.first_disjoint (subset_closure hh) (subset_closure hxright)
  have hx1 : 1 < x := lt_trans C.order.2.2.2.2.2.2.1 hx.1
  have hq : star (Beta.z₂ (x : ℂ)) = Beta.z₂ x := by rw [z₂_real_exterior (Or.inr hx1)]; simp
  rw [raw_jump_right _ _ _ hx1]
  simp only [lensSide,ite_true,Bool.false_eq_true,ite_false,hq,hxleft,hxright,mul_one,
    show (7 : Fin 9) ≠ 1 by norm_num,show (7 : Fin 9) ≠ 4 by norm_num,
    Matrix.single_zero,add_zero,Matrix.mul_one,one_mul,neg_mul,neg_one_mul]
  convert opened_first_row (Beta.z₂ x ^ (2*(Beta.tuple P j o).g)*k) (rawRowWeight (Beta.tuple P j o) t true x) ha using 1 <;> congr 2 <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

