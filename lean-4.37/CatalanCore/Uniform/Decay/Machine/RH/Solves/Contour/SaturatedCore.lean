module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensReduction
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Slit
@[expose] public section
set_option autoImplicit false
open Matrix Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

theorem preimage_star_mul {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    star (Beta.z₂ (x : ℂ))*Beta.z₂ x = 1 := by
  simpa [Complex.star_def,Beta.norm_z₂_eq_one hx] using Complex.conj_mul' (Beta.z₂ (x : ℂ))

theorem saturated_core {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 2) :
    (lensSide P D j t k o 2 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
      lensSide P D j t k o 2 true x =
      diagonal (![Beta.z₂ x^(2*(Beta.tuple P j o).g),
        -(star (Beta.z₂ (x : ℂ)))^(2*(Beta.tuple P j o).g),1,1] : Fin 4 → ℂ) + single 0 1 1 := by
  obtain ⟨xL,hLu,htrace,hnegative,hclosed⟩ := hD.left_trace
  have hxleft : (x : ℂ) ∈ D.left := (htrace x).mpr ⟨lt_trans hLu (lt_trans C.order.1 hx.1),hx.2⟩
  have hx0 : x < 0 := lt_trans hx.2 C.order.2.2.1
  have hxx : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,le_trans hx0.le (by norm_num)⟩
  have hprod : (star (Beta.z₂ (x : ℂ)))^(2*(Beta.tuple P j o).g) * Beta.z₂ x^(2*(Beta.tuple P j o).g) = 1 := by
    rw [← mul_zpow,preimage_star_mul hxx,_root_.one_zpow]
  rw [lensSide_offband P D j t k o 2 (by norm_num) (by norm_num) (by norm_num) false x,
    lensSide_offband P D j t k o 2 (by norm_num) (by norm_num) (by norm_num) true x]
  simp only [Bool.false_eq_true,ite_false,ite_true,hxleft,mul_one]
  rw [raw_jump_negative_inner _ _ _ hx.1 hx0,elementary_inverse 1 0 (by norm_num)]
  have hh := saturated_jump (Beta.z₂ x^(2*(Beta.tuple P j o).g)) ((star (Beta.z₂ (x : ℂ)))^(2*(Beta.tuple P j o).g))
  simpa only [hprod,sub_self,Matrix.single_zero,add_zero,freeSwap] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

