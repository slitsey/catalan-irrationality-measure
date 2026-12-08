module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!# The one principal square root of the evaluator (ev-carlson round 2)

`csqrt w = w ^ (1/2 : ℂ)` (Mathlib principal power). `CarlsonDefs` and `FixedSqrt` both import this
file; neither declares its own. `csqrt_eq_exp` is the form the certified-sqrt proofs use.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

/-- The principal square root. -/
noncomputable def csqrt (w : ℂ) : ℂ := w ^ (1 / 2 : ℂ)

theorem csqrt_eq_exp (z : ℂ) :
    csqrt z = if z = 0 then 0 else Complex.exp (Complex.log z / 2) := by
  by_cases hz : z = 0
  · rw [if_pos hz, hz, csqrt, Complex.zero_cpow (by norm_num)]
  · rw [if_neg hz, csqrt, Complex.cpow_def_of_ne_zero hz]
    congr 1
    ring

theorem csqrt_eq_exp_of_ne {z : ℂ} (hz : z ≠ 0) : csqrt z = Complex.exp (Complex.log z / 2) := by
  rw [csqrt_eq_exp, if_neg hz]

theorem csqrt_mul_self (w : ℂ) : csqrt w * csqrt w = w := by
  have h := Complex.cpow_nat_inv_pow w (n := 2) (by norm_num)
  have e : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  unfold csqrt
  rw [e, ← sq]
  exact h

theorem csqrt_ne_zero {w : ℂ} (h : w ≠ 0) : csqrt w ≠ 0 := by
  intro h0
  apply h
  rw [← csqrt_mul_self w, h0, zero_mul]

theorem log_div_two_im (z : ℂ) : (Complex.log z / 2).im = Complex.arg z / 2 := by
  rw [Complex.div_ofNat_im, Complex.log_im]

theorem csqrt_re_nonneg (z : ℂ) : 0 ≤ (csqrt z).re := by
  by_cases hz : z = 0
  · simp [csqrt_eq_exp, hz]
  · rw [csqrt_eq_exp_of_ne hz, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have h1 := Complex.neg_pi_lt_arg z
      rw [log_div_two_im]; linarith
    · have h2 := Complex.arg_le_pi z
      rw [log_div_two_im]; linarith

end CatalanCore.Uniform.Decay.Machine.Eval
