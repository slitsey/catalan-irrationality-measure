module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LocalProof
open scoped BigOperators
variable {n : ℕ}

theorem derivative (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (w : ℂ) :
    HasDerivAt (polyVal p x t) (polyVal (derivY p) x t w) w := by
  induction p with
  | nil => change HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 w; exact hasDerivAt_const w 0
  | cons m p ih =>
    change HasDerivAt (fun z => (((m.a : ℂ) + m.b * Complex.I) * (∏ k, (x k : ℂ) ^ m.e k) * (t : ℂ) ^ m.i) * z ^ m.j + polyVal p x t z) _ w
    have hd := (hasDerivAt_pow m.j w).const_mul
      (((m.a : ℂ) + m.b * Complex.I) * (∏ k, (x k : ℂ) ^ m.e k) * (t : ℂ) ^ m.i)
    by_cases hj : m.j = 0
    · convert ih.const_add (((m.a : ℂ) + m.b * Complex.I) * (∏ k, (x k : ℂ) ^ m.e k) * (t : ℂ) ^ m.i) using 1 <;> simp [polyVal, derivY, hj]
    · convert hd.add ih using 1 <;>
        simp [polyVal, derivY, hj, Rat.cast_mul, Rat.cast_natCast] <;> ring

private theorem coeff_bound (a b : ℚ) : ‖(a : ℂ) + b * Complex.I‖ ≤ |(a : ℝ)| + |(b : ℝ)| := by
  calc
    _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = _ := by simp only [norm_mul, Complex.norm_ratCast, Complex.norm_I, mul_one]

theorem bound (p : List (Term n)) {x X : Fin n → ℝ} {t T W : ℝ} {w : ℂ}
    (hx : ∀ k, |x k| ≤ X k) (ht : |t| ≤ T) (hw : ‖w‖ ≤ W) :
    ‖polyVal p x t w‖ ≤ absVal p X T W := by
  have hX : ∀ k, 0 ≤ X k := fun k => (abs_nonneg _).trans (hx k)
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  have hW : 0 ≤ W := (norm_nonneg _).trans hw
  induction p with
  | nil => simp [polyVal, absVal]
  | cons m p ih =>
    simp only [polyVal, List.map_cons, List.sum_cons, absVal] at ih ⊢
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul (coeff_bound m.a m.b)
          (Finset.prod_le_prod₀ (fun k _ => by positivity)
            (fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hx k) _))
          (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.prod_nonneg (fun k _ => pow_nonneg (hX k) _))))
      (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity) (mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.prod_nonneg (fun k _ => pow_nonneg (hX k) _))) (pow_nonneg hT _))

end CatalanCore.Uniform.Decay.Machine.LocalProof


