module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Arithmetic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

open MeasureTheory

def coefficient (B : ℕ) (a : ℤ × ℤ) : Gaussian :=
  (a.1 / (2 ^ B : ℕ), a.2 / (2 ^ B : ℕ))

theorem coefficient_cast (B : ℕ) (a : ℤ × ℤ) :
    toC (coefficient B a) = ((a.1 : ℂ) + a.2 * Complex.I) / 2 ^ B := by
  have h : coefficient B a = gscale ((2 ^ B : ℚ)⁻¹) (a.1, a.2) := by
    ext <;> simp [coefficient, gscale, div_eq_mul_inv, mul_comm]
  rw [h, toC_gscale]
  have hc : toC ((a.1 : ℚ), (a.2 : ℚ)) = (a.1 : ℂ) + a.2 * Complex.I := by
    apply Complex.ext <;> simp [toC]
  rw [hc]
  push_cast
  ring

def seriesValue (B : ℕ) (l : List (ℤ × ℤ)) (τ : ℚ) : Gaussian :=
  l.foldr (fun a s => gadd (coefficient B a) (gscale τ s)) (0, 0)

theorem seriesValue_cast (B : ℕ) (l : List (ℤ × ℤ)) (τ : ℚ) :
    toC (seriesValue B l τ) = Fast.polyAt B l τ := by
  induction l with
  | nil => apply Complex.ext <;> simp [seriesValue, Fast.polyAt, toC]
  | cons a l ih =>
    simp only [seriesValue, List.foldr_cons, toC_gadd, toC_gscale] at *
    rw [coefficient_cast, ih]
    rfl

theorem continuous_polyAt (B : ℕ) (l : List (ℤ × ℤ)) :
    Continuous (Fast.polyAt B l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    exact continuous_const.add (Complex.continuous_ofReal.mul ih)

/-- Exact moments, used for the correctness proof; the executable integral uses integer weights. -/
def moments (B : ℕ) : List (ℤ × ℤ) → ℕ → ℚ → ℚ → Gaussian
  | [], _, _, _ => (0, 0)
  | c :: cs, k, a, b =>
    gadd (gscale ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1)) (coefficient B c))
      (moments B cs (k + 1) a b)

private theorem weighted_cons (B k : ℕ) (c : ℤ × ℤ) (cs : List (ℤ × ℤ)) (t : ℝ) :
    (t : ℂ) ^ k * Fast.polyAt B (c :: cs) t =
      (t : ℂ) ^ k * toC (coefficient B c) + (t : ℂ) ^ (k + 1) * Fast.polyAt B cs t := by
  rw [coefficient_cast]
  simp only [Fast.polyAt, List.foldr_cons, pow_succ]
  ring

theorem integral_moments (B : ℕ) (l : List (ℤ × ℤ)) (k : ℕ) (a b : ℚ) :
    (∫ t in (a : ℝ)..b, (t : ℂ) ^ k * Fast.polyAt B l t) = toC (moments B l k a b) := by
  induction l generalizing k with
  | nil =>
    simp only [Fast.polyAt, List.foldr_nil, mul_zero, intervalIntegral.integral_zero, moments]
    apply Complex.ext <;> simp [toC]
  | cons c cs ih =>
    simp_rw [weighted_cons]
    have hc : Continuous (fun t : ℝ => (t : ℂ) ^ k * toC (coefficient B c)) :=
      (Complex.continuous_ofReal.pow k).mul continuous_const
    have hs : Continuous (fun t : ℝ => (t : ℂ) ^ (k + 1) * Fast.polyAt B cs t) :=
      (Complex.continuous_ofReal.pow (k + 1)).mul (continuous_polyAt B cs)
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_mul_const, ih]
    have hp : (∫ t in (a : ℝ)..b, (t : ℂ) ^ k) =
        (((b : ℝ) ^ (k + 1) - (a : ℝ) ^ (k + 1)) / (k + 1) : ℝ) := by
      simp_rw [← Complex.ofReal_pow]
      rw [intervalIntegral.integral_ofReal, integral_pow]
    rw [hp]
    simp only [moments, toC_gadd, toC_gscale]
    congr 1
    push_cast
    rfl

theorem integral_affine (B : ℕ) (l : List (ℤ × ℤ)) (a b t₀ h : ℚ) (hh : h ≠ 0) :
    (∫ t in (a : ℝ)..b, Fast.polyAt B l ((t - t₀) / h)) =
      toC (gscale h (moments B l 0 ((a - t₀) / h) ((b - t₀) / h))) := by
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub (Fast.polyAt B l) (by exact_mod_cast hh)]
  have hm := integral_moments B l 0 ((a - t₀) / h) ((b - t₀) / h)
  simp only [pow_zero, one_mul] at hm
  push_cast at hm
  simp only [sub_div] at hm
  rw [hm, toC_gscale, Complex.real_smul]
  norm_cast

end CatalanCore.Uniform.Decay.Machine.Guess
