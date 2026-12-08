module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set Metric
open scoped ComplexConjugate

/-- The normalized disc coordinate of a double cover branched at a point
of the upper half-plane. The deck involution is negation in this coordinate. -/
noncomputable def upperDoubleCoverProjection (a t : ℂ) : ℂ :=
  (a - conj a * t ^ 2) / (1 - t ^ 2)

private theorem diskNormSq_lt_one {t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    Complex.normSq (t ^ 2) < 1 := by
  have small : ‖t‖ < 1 := by simpa only [mem_ball_zero_iff] using inside
  have powSmall : ‖t ^ 2‖ < 1 := by
    rw [Complex.norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) small (by decide)
  rw [Complex.normSq_eq_norm_sq]
  exact pow_lt_one₀ (norm_nonneg _) powSmall (by decide)

theorem upperDoubleCover_denominator_ne_zero {t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    1 - t ^ 2 ≠ 0 := by
  intro hz
  have eq : t ^ 2 = 1 := (sub_eq_zero.mp hz).symm
  have small := diskNormSq_lt_one inside
  rw [eq, Complex.normSq_one] at small
  exact (lt_irrefl 1) small

theorem upperDoubleCoverProjection_im (a t : ℂ) :
    (upperDoubleCoverProjection a t).im =
      a.im * (1 - Complex.normSq (t ^ 2)) / Complex.normSq (1 - t ^ 2) := by
  unfold upperDoubleCoverProjection
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im,
    Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.normSq_apply]
  ring

theorem upperDoubleCoverProjection_im_pos {a t : ℂ}
    (above : 0 < a.im) (inside : t ∈ ball (0 : ℂ) 1) :
    0 < (upperDoubleCoverProjection a t).im := by
  rw [upperDoubleCoverProjection_im]
  exact div_pos (mul_pos above (sub_pos.mpr (diskNormSq_lt_one inside)))
    (Complex.normSq_pos.mpr (upperDoubleCover_denominator_ne_zero inside))

@[simp] theorem upperDoubleCoverProjection_zero (a : ℂ) :
    upperDoubleCoverProjection a 0 = a := by simp [upperDoubleCoverProjection]

@[simp] theorem upperDoubleCoverProjection_neg (a t : ℂ) :
    upperDoubleCoverProjection a (-t) = upperDoubleCoverProjection a t := by
  simp [upperDoubleCoverProjection]

private theorem upperDoubleCover_branch_ne_conjugate {a : ℂ} (above : 0 < a.im) : a - conj a ≠ 0 := by
  intro hz
  have h := congrArg Complex.im (sub_eq_zero.mp hz)
  rw [Complex.conj_im] at h
  linarith

theorem upperDoubleCoverProjection_hasDerivAt (a : ℂ) {t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    HasDerivAt (upperDoubleCoverProjection a) (2 * t * (a - conj a) / (1 - t ^ 2) ^ 2) t := by
  have hsq : HasDerivAt (fun t : ℂ => t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hnum := HasDerivAt.sub (hasDerivAt_const t a) (HasDerivAt.const_mul (conj a) hsq)
  have hden := HasDerivAt.sub (hasDerivAt_const t (1 : ℂ)) hsq
  have q : HasDerivAt (upperDoubleCoverProjection a)
      (((0 - conj a * (2 * t)) * (1 - t ^ 2) - (a - conj a * t ^ 2) * (0 - 2 * t)) /
        (1 - t ^ 2) ^ 2) t :=
    HasDerivAt.fun_div hnum hden (upperDoubleCover_denominator_ne_zero inside)
  have numerator : (0 - conj a * (2 * t)) * (1 - t ^ 2) - (a - conj a * t ^ 2) * (0 - 2 * t) =
      2 * t * (a - conj a) := by ring
  simpa only [numerator] using q

theorem upperDoubleCoverProjection_deriv_eq_zero {a t : ℂ}
    (above : 0 < a.im) (inside : t ∈ ball (0 : ℂ) 1) :
    deriv (upperDoubleCoverProjection a) t = 0 ↔ t = 0 := by
  rw [(upperDoubleCoverProjection_hasDerivAt a inside).deriv]
  simp [div_eq_zero_iff, upperDoubleCover_branch_ne_conjugate above,
    upperDoubleCover_denominator_ne_zero inside]

/-- The projection's fibre is the single deck orbit, including its one
ramified point. -/
theorem upperDoubleCoverProjection_fibre {a t u : ℂ} (above : 0 < a.im)
    (tInside : t ∈ ball (0 : ℂ) 1) (uInside : u ∈ ball (0 : ℂ) 1) :
    upperDoubleCoverProjection a t = upperDoubleCoverProjection a u ↔ t = u ∨ t = -u := by
  constructor
  · intro equal
    have cross := (div_eq_div_iff (upperDoubleCover_denominator_ne_zero tInside)
      (upperDoubleCover_denominator_ne_zero uInside)).mp equal
    have algebra : (a - conj a) * (t ^ 2 - u ^ 2) = 0 := by
      calc
        _ = (a - conj a * t ^ 2) * (1 - u ^ 2) - (a - conj a * u ^ 2) * (1 - t ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr cross
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp ((mul_eq_zero.mp algebra).resolve_left
      (upperDoubleCover_branch_ne_conjugate above)))
  · rintro (rfl | rfl)
    · rfl
    · exact upperDoubleCoverProjection_neg a u

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.upperDoubleCoverProjection_fibre
