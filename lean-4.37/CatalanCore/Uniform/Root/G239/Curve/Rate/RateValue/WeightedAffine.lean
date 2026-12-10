module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

 theorem weighted_affine_error {n : ℕ} (w x c d e : Fin n → ℝ) (σ : ℝ)
    (he : ∀ i, |x i-c i-σ*d i|≤e i) :
    |(∑ i, w i*x i)-(∑ i, w i*c i)-σ*(∑ i, w i*d i)|≤∑ i, |w i| *e i := by
  have hid : (∑ i, w i*x i)-(∑ i, w i*c i)-σ*(∑ i, w i*d i)=
      ∑ i, w i*(x i-c i-σ*d i) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hid]
  calc
    |∑ i, w i*(x i-c i-σ*d i)|≤∑ i, |w i*(x i-c i-σ*d i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |w i| *|x i-c i-σ*d i| := by simp only [abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (abs_nonneg _))

 theorem weighted_affine_lower {n : ℕ} (w x c d e : Fin n → ℝ) (σ r : ℝ)
    (hσ : |σ|≤r) (he : ∀ i, |x i-c i-σ*d i|≤e i) :
    (∑ i, w i*c i)-r*|∑ i, w i*d i|-(∑ i, |w i| *e i)≤∑ i, w i*x i := by
  have herr := (abs_le.mp (weighted_affine_error w x c d e σ he)).1
  have hm := mul_le_mul_of_nonneg_right hσ (abs_nonneg (∑ i, w i*d i))
  rw [← abs_mul] at hm
  have hn := neg_abs_le (σ*(∑ i, w i*d i))
  linarith

#print axioms weighted_affine_error
#print axioms weighted_affine_lower
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
