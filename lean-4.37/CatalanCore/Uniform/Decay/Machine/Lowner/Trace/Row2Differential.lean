module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Data

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Polynomial

noncomputable def differentialNumerator (v z : ℝ) : ℝ :=
  -(18113 / 29580 : ℝ) * v +
    (-(245613239989 / 113790680820000 : ℝ) - (130777 / 59160 : ℝ) * v) * z +
    (-(1257166073683 / 113790680820000 : ℝ) + (411209 / 59160 : ℝ) * v) * z ^ 2 +
    ((763400209 / 24523853625 : ℝ) - 4 * v) * z ^ 3

/-- Exact cubic numerator after the infinity coefficient cancellations. -/
theorem differentialNumerator_balance (v z : ℝ) :
    2 * z * Numbers.p z * differentialNumerator v z =
      2 * Numbers.E z * Numbers.np z - Numbers.n v z * Numbers.p z * Numbers.B z := by
  norm_num [differentialNumerator, Numbers.p, Numbers.E, Numbers.q, Numbers.np,
    Numbers.n, Numbers.B, Numbers.e, Numbers.k, Numbers.b, Numbers.d,
    Numbers.a, Numbers.c, Numbers.g]
  <;> ring

theorem characteristic_eval (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v) (z : ℝ) :
    Numbers.n v.v z ^ 2 - Numbers.E z =
      v.A * (z - v.s) ^ 2 * ((z - v.xi) ^ 2 + v.eta ^ 2) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval z) hv.factor
  simpa [Numbers.numerator, Numbers.energy, Numbers.n, Numbers.E, Numbers.p, Numbers.q] using h

theorem characteristic_derivative_at_s (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v) :
    2 * Numbers.n v.v v.s * Numbers.np v.s - Numbers.p v.s * Numbers.B v.s = 0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.derivative.eval v.s) hv.factor
  convert h using 1 <;>
    simp [Numbers.numerator, Numbers.energy, Numbers.n, Numbers.np, Numbers.p, Numbers.q,
      Numbers.B, Polynomial.derivative_mul, Polynomial.derivative_pow] <;> ring

theorem differentialNumerator_s (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v) :
    differentialNumerator v.v v.s = 0 := by
  have hs := characteristic_eval v hv v.s
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at hs
  have he : Numbers.n v.v v.s ^ 2 = Numbers.E v.s := sub_eq_zero.mp hs
  have hd := characteristic_derivative_at_s v hv
  have hz : 2 * v.s * Numbers.p v.s * differentialNumerator v.v v.s = 0 := by
    rw [differentialNumerator_balance, ← he]
    linear_combination Numbers.n v.v v.s * hd
  have hp : 0 < Numbers.p v.s := by
    unfold Numbers.p
    exact mul_pos (sq_pos_of_pos hv.s_pos) (add_pos hv.s_pos (by norm_num [Numbers.g]))
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos (mul_pos (by norm_num) hv.s_pos) hp))

#print axioms differentialNumerator_s

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
