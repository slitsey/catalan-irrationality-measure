module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Mass

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

open Polynomial

private theorem real_natAbs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs k)
 theorem gaussian_norm_mass (c : GaussianInt) : ‖GaussianInt.toComplex c‖ ≤ (gaussianMass c : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (c : ℂ)
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at h
  simpa only [gaussianMass, Nat.cast_add, real_natAbs] using h

/-- The exact coefficient l1 bound on the whole complex unit disc. -/
theorem gaussian_eval_mass_range (p : Polynomial GaussianInt) (s : ℕ)
    (hs : p.natDegree < s) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval₂ GaussianInt.toComplex z‖ ≤
      ((∑ i ∈ Finset.range s, gaussianMass (p.coeff i) : ℕ) : ℝ) := by
  rw [Polynomial.eval₂_eq_sum_range' GaussianInt.toComplex hs]
  calc
    ‖∑ i ∈ Finset.range s, GaussianInt.toComplex (p.coeff i)*z^i‖ ≤
        ∑ i ∈ Finset.range s, ‖GaussianInt.toComplex (p.coeff i)*z^i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range s, (gaussianMass (p.coeff i) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (gaussian_norm_mass _) (pow_le_one₀ (norm_nonneg _) hz)
        (by positivity) (by positivity)).trans_eq (mul_one _)
    _ = _ := by simp

 theorem gaussian_constant_lower (c : GaussianInt) :
    ((max c.re.natAbs c.im.natAbs : ℕ) : ℝ) ≤ ‖GaussianInt.toComplex c‖ := by
  have hr := Complex.abs_re_le_norm (c : ℂ)
  have hi := Complex.abs_im_le_norm (c : ℂ)
  rw [← GaussianInt.intCast_re] at hr
  rw [← GaussianInt.intCast_im] at hi
  have hr' : (c.re.natAbs : ℝ) ≤ ‖(c : ℂ)‖ := by simpa only [real_natAbs] using hr
  have hi' : (c.im.natAbs : ℝ) ≤ ‖(c : ℂ)‖ := by simpa only [real_natAbs] using hi
  simpa only [Nat.cast_max] using max_le hr' hi'

end CatalanCore.Uniform.Decay.Machine.Fast.Packing

