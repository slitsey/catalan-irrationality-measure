module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealPowers
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
@[expose] public section
set_option autoImplicit false
open Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem rowProduct_right (p : Beta.Tuple) {x : ℝ} (hx : 1 < x) :
    rowProduct p x = (‖rowProduct p x‖ : ℂ) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hA : 0 < 1-1/x := sub_pos.mpr ((div_lt_one hx0).mpr hx)
  have hcast : (1-1/(x : ℂ)) = ((1-1/x : ℝ) : ℂ) := by push_cast; rfl
  have hq : Beta.z₂ (x : ℂ) ^ (-p.g) = (‖Beta.z₂ (x : ℂ)^(-p.g)‖ : ℂ) := by
    rw [z₂_real_exterior (Or.inr hx)]
    exact real_zpow_positive _ (z₂_re_pos hx) _
  have ha : (1-1/(x : ℂ))^p.h = (‖(1-1/(x : ℂ))^p.h‖ : ℂ) := by
    rw [hcast]
    exact real_zpow_positive _ hA _
  have hz := real_zpow_positive x hx0 (-p.C)
  calc
    rowProduct p x = (‖Beta.z₂ (x : ℂ)^(-p.g)‖ : ℂ) *
        (‖(1-1/(x : ℂ))^p.h‖ : ℂ) * (‖(x : ℂ)^(-p.C)‖ : ℂ) := by
      unfold rowProduct
      exact congrArg₂ (fun u v : ℂ => u*v) (congrArg₂ (fun u v : ℂ => u*v) hq ha) hz
    _ = _ := by simp [rowProduct,norm_mul,Complex.ofReal_mul]

theorem rowProduct_left (p : Beta.Tuple) {x : ℝ} (hx : x < -1) :
    rowProduct p x = (-1 : ℂ)^(p.g+p.C) * (‖rowProduct p x‖ : ℂ) := by
  have hx0 : x < 0 := lt_trans hx (by norm_num)
  have hA : 0 < 1-1/x := by have h := div_neg_of_pos_of_neg zero_lt_one hx0; linarith
  have hcast : (1-1/(x : ℂ)) = ((1-1/x : ℝ) : ℂ) := by push_cast; rfl
  have hq : Beta.z₂ (x : ℂ) ^ (-p.g) = (-1 : ℂ)^p.g*(‖Beta.z₂ (x : ℂ)^(-p.g)‖ : ℂ) := by
    rw [z₂_real_exterior (Or.inl hx)]
    simpa only [neg_one_zpow_neg] using real_zpow_negative _ (z₂_re_neg hx) (-p.g)
  have ha : (1-1/(x : ℂ))^p.h = (‖(1-1/(x : ℂ))^p.h‖ : ℂ) := by
    rw [hcast]
    exact real_zpow_positive _ hA _
  have hz : (x : ℂ)^(-p.C) = (-1 : ℂ)^p.C*(‖(x : ℂ)^(-p.C)‖ : ℂ) := by
    simpa only [neg_one_zpow_neg] using real_zpow_negative x hx0 (-p.C)
  have hs : (-1 : ℂ)^(p.g+p.C) = (-1 : ℂ)^p.g * (-1 : ℂ)^p.C := zpow_add₀ (by norm_num) _ _
  calc
    rowProduct p x = ((-1 : ℂ)^p.g*(‖Beta.z₂ (x : ℂ)^(-p.g)‖ : ℂ)) *
        (‖(1-1/(x : ℂ))^p.h‖ : ℂ) * ((-1 : ℂ)^p.C*(‖(x : ℂ)^(-p.C)‖ : ℂ)) := by
      unfold rowProduct
      exact congrArg₂ (fun u v : ℂ => u*v) (congrArg₂ (fun u v : ℂ => u*v) hq ha) hz
    _ = _ := by rw [hs]; simp only [rowProduct,norm_mul,Complex.ofReal_mul]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

