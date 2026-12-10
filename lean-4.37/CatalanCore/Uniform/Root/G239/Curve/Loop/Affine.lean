module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open scoped BigOperators

noncomputable def affineLinear {ι : Type*} [Fintype ι] (d : ι → ℂ) (η : ι → ℝ) : ℂ :=
  ∑ i, (η i:ℂ)*d i

theorem norm_affineLinear_le {ι : Type*} [Fintype ι] (d : ι → ℂ) (η : ι → ℝ)
    (hη : ∀ i, |η i|≤1) : ‖affineLinear d η‖ ≤ ∑ i, ‖d i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hη i)

theorem affineLinear_add {ι : Type*} [Fintype ι] (d e : ι → ℂ) (η : ι → ℝ) :
    affineLinear (fun i => d i+e i) η=affineLinear d η+affineLinear e η := by
  simp [affineLinear,mul_add,Finset.sum_add_distrib]

theorem affineLinear_product {ι : Type*} [Fintype ι] (c d : ℂ) (v w : ι → ℂ)
    (η : ι → ℝ) :
    affineLinear (fun i => c*w i+v i*d) η=c*affineLinear w η+affineLinear v η*d := by
  simp only [affineLinear,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- A scalar majorant bounds all nonlinear parameter terms; first-order cancellation is retained. -/
theorem norm_affine_product_remainder (c d v w r s : ℂ) :
    ‖(c+v+r)*(d+w+s)-c*d-(c*w+v*d)‖ ≤
      ‖c‖*‖s‖+‖d‖*‖r‖+‖v‖*‖w‖+‖v‖*‖s‖+‖w‖*‖r‖+‖r‖*‖s‖ := by
  have he : (c+v+r)*(d+w+s)-c*d-(c*w+v*d)=
      c*s+d*r+v*w+v*s+w*r+r*s := by ring
  rw [he]
  calc
    _ ≤ ‖c*s+d*r+v*w+v*s+w*r‖+‖r*s‖ := norm_add_le _ _
    _ ≤ (‖c*s+d*r+v*w+v*s‖+‖w*r‖)+‖r*s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖c*s+d*r+v*w‖+‖v*s‖)+‖w*r‖)+‖r*s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (((‖c*s+d*r‖+‖v*w‖)+‖v*s‖)+‖w*r‖)+‖r*s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((((‖c*s‖+‖d*r‖)+‖v*w‖)+‖v*s‖)+‖w*r‖)+‖r*s‖ := by gcongr; exact norm_add_le _ _
    _ = _ := by simp only [norm_mul]

#print axioms norm_affine_product_remainder
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
