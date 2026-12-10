module

public import CatalanCore.Uniform.Root.G239.Curve.PolynomialDerivative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem linearFunctional_apply_pi {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v=∑ j, v j*L (Pi.single j 1) := by
  classical
  have hv : v=∑ j, v j • Pi.single j (1 : ℝ) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    L v=L (∑ j, v j • Pi.single j (1 : ℝ)) := congrArg L hv
    _=_ := by rw [map_sum]; simp only [map_smul,smul_eq_mul]

theorem gradient_difference_bound {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ))
    (c x w B : Fin n → ℝ) (delta : ℝ) (hd : 0≤delta) (hw : ∀ j, 0≤w j)
    (hxc : ∀ j, |x j-c j|≤w j*delta)
    (hderiv : ∀ s∈Set.Icc (0 : ℝ) 1,
      HasFDerivAt F (D (AffineMap.lineMap c x s)) (AffineMap.lineMap c x s))
    (hgrad : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      |D (AffineMap.lineMap c x s) (Pi.single j 1)|≤B j) :
    |F x-F c|≤delta*∑ j, w j*B j := by
  have hpath : ∀ s∈Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => F (AffineMap.lineMap c x u))
        (D (AffineMap.lineMap c x s) (x-c)) (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    exact ((hderiv s hs).comp_hasDerivAt s AffineMap.hasDerivAt_lineMap).hasDerivWithinAt
  have hbound : ∀ s∈Set.Ico (0 : ℝ) 1,
      ‖D (AffineMap.lineMap c x s) (x-c)‖≤delta*∑ j, w j*B j := by
    intro s hs
    rw [linearFunctional_apply_pi,Real.norm_eq_abs]
    calc
      _≤∑ j, |x j-c j| * |D (AffineMap.lineMap c x s) (Pi.single j 1)| := by
        simpa only [Pi.sub_apply,abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j : Fin n => (x-c) j*D (AffineMap.lineMap c x s) (Pi.single j 1)) Finset.univ
      _≤∑ j, (w j*delta)*B j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul (hxc j) (hgrad s ⟨hs.1,hs.2.le⟩ j)
          (abs_nonneg _) (mul_nonneg (hw j) hd)
      _=_ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hpath hbound
  simpa only [AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,Real.norm_eq_abs] using h

theorem lineMap_box_deviation {n : ℕ} (c x w : Fin n → ℝ) (delta : ℝ)
    (hd : 0≤delta) (hw : ∀ j, 0≤w j) (hxc : ∀ j, |x j-c j|≤w j*delta)
    (s : ℝ) (hs : s∈Set.Icc (0 : ℝ) 1) (j : Fin n) :
    |AffineMap.lineMap c x s j-c j|≤w j*delta := by
  have he : AffineMap.lineMap c x s j-c j=s*(x j-c j) := by
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,abs_mul,abs_of_nonneg hs.1]
  calc
    s * |x j-c j| ≤ s*(w j*delta) := mul_le_mul_of_nonneg_left (hxc j) hs.1
    _≤w j*delta := mul_le_of_le_one_left (mul_nonneg (hw j) hd) hs.2

#print axioms gradient_difference_bound
#print axioms lineMap_box_deviation

end CatalanCore.Uniform.Root.G239.Curve
