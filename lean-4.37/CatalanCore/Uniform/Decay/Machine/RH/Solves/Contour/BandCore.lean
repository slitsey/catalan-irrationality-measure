module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensReduction
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

noncomputable def rowSwap (a : ℂ) : Mat := !![0,0,a,0; 0,1,0,0; -a⁻¹,0,0,0; 0,0,0,1]

theorem opened_first_row (c a : ℂ) (ha : a ≠ 0) :
    ((1+single (1 : Fin 4) (0 : Fin 4) c)*(1+single (2 : Fin 4) (0 : Fin 4) a⁻¹))⁻¹ *
      (1+single (0 : Fin 4) (2 : Fin 4) a+single (1 : Fin 4) (2 : Fin 4) (c*a)) *
      ((1+single (1 : Fin 4) (0 : Fin 4) c)*(1+single (2 : Fin 4) (0 : Fin 4) (-a⁻¹))) = rowSwap a := by
  rw [Matrix.mul_inv_rev,elementary_inverse 2 0 (by norm_num),elementary_inverse 1 0 (by norm_num)]
  have hf := exterior_first_lens c a (c*a)
  simp only [sub_self,Matrix.single_zero,add_zero] at hf
  calc
    _ = (1+single (2 : Fin 4) (0 : Fin 4) (-a⁻¹))*
        ((1+single (1 : Fin 4) (0 : Fin 4) (-c))*
          (1+single (0 : Fin 4) (2 : Fin 4) a+single (1 : Fin 4) (2 : Fin 4) (c*a))*
          (1+single (1 : Fin 4) (0 : Fin 4) c))*
        (1+single (2 : Fin 4) (0 : Fin 4) (-a⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = rowSwap a := by rw [hf]; exact opened_row_jump a ha

set_option maxHeartbeats 800000 in
theorem left_band_core {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 1)
    (ha : rawRowWeight (Beta.tuple P j o) t false x ≠ 0) :
    (lensSide P D j t k o 1 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
      lensSide P D j t k o 1 true x = rowSwap (rawRowWeight (Beta.tuple P j o) t false x) := by
  obtain ⟨xL,hLu,htrace,_⟩ := hD.left_trace
  have hxleft : (x : ℂ) ∈ D.left := (htrace x).mpr ⟨lt_trans hLu hx.1,lt_trans hx.2 C.order.2.1⟩
  have hq : star (Beta.z₂ (x : ℂ)) = Beta.z₂ x := by rw [z₂_real_exterior (Or.inl hx.2)]; simp
  rw [raw_jump_left _ _ _ hx.2]
  simp only [lensSide,ite_true,Bool.false_eq_true,ite_false,hq,hxleft,mul_one,
    show (1 : Fin 9) ≠ 4 by norm_num,Matrix.single_zero,add_zero,Matrix.mul_one,one_mul,neg_mul,neg_one_mul]
  exact opened_first_row (Beta.z₂ x ^ (2*(Beta.tuple P j o).g)) (rawRowWeight (Beta.tuple P j o) t false x) ha

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams


