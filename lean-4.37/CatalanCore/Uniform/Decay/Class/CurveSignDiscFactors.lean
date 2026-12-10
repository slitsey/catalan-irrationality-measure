module

public import CatalanCore.Uniform.Decay.Class.CurveSignUpperDoubleCover
public import CatalanCore.Uniform.Decay.Class.CurveSignDiscPhase
public import CatalanCore.Uniform.Decay.Class.PeriodEvalQuarticPaths
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set Metric
open scoped ComplexConjugate

/-- Repeated real roots carry the exact multiplicities of the closed-form
polynomial. Each principal square root is regular in the upper half-plane. -/
noncomputable def realFactorRadical (roots : List ℝ) (z : ℂ) : ℂ :=
  (roots.map (fun (r : ℝ) => (z - (r : ℂ)).sqrt)).prod

noncomputable def realFactorPolynomial (roots : List ℝ) : Polynomial ℂ :=
  (roots.map (fun (r : ℝ) => Polynomial.X - Polynomial.C (r : ℂ))).prod

theorem realFactorRadical_sq (roots : List ℝ) (z : ℂ) :
    realFactorRadical roots z ^ 2 = (realFactorPolynomial roots).eval z := by
  induction roots with
  | nil => simp [realFactorRadical, realFactorPolynomial]
  | cons r roots ih =>
    change ((z - (r : ℂ)).sqrt * realFactorRadical roots z) ^ 2 =
      ((Polynomial.X - Polynomial.C (r : ℂ)) * realFactorPolynomial roots).eval z
    rw [mul_pow, ih, CatalanCore.Uniform.Decay.CurveSign.PeriodEval.principalSqrt_square]
    simp

private theorem sub_real_ne_zero {z : ℂ} (above : 0 < z.im) (r : ℝ) : z - (r : ℂ) ≠ 0 := by
  intro zero
  have imaginary := congrArg Complex.im (sub_eq_zero.mp zero)
  simp only [Complex.ofReal_im] at imaginary
  exact above.ne' imaginary

theorem realFactorRadical_ne_zero (roots : List ℝ) {z : ℂ} (above : 0 < z.im) :
    realFactorRadical roots z ≠ 0 := by
  induction roots with
  | nil => simp [realFactorRadical]
  | cons r roots ih =>
    have factor : (z - (r : ℂ)).sqrt ≠ 0 := by
      intro zero
      apply sub_real_ne_zero above r
      rw [← CatalanCore.Uniform.Decay.CurveSign.PeriodEval.principalSqrt_square (z - (r : ℂ)), zero]
      norm_num
    exact mul_ne_zero factor ih

theorem realFactorRadical_differentiableAt (roots : List ℝ) {z : ℂ} (above : 0 < z.im) :
    DifferentiableAt ℂ (realFactorRadical roots) z := by
  induction roots with
  | nil => exact differentiableAt_const 1
  | cons r roots ih =>
    have slit : z - (r : ℂ) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      right
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using above.ne'
    exact ((Complex.differentiableAt_sqrt slit).comp z (differentiableAt_id.sub_const _)).mul ih

theorem upperDoubleCoverProjection_branch_factor {a t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    upperDoubleCoverProjection a t - a =
      (upperDoubleCoverProjection a t - conj a) * t ^ 2 := by
  unfold upperDoubleCoverProjection
  field_simp [upperDoubleCover_denominator_ne_zero inside]
  ring

/-- Exact factors for one-branch upper covers. The normalized radical
absorbs the ramification in the disc coordinate and leaves only real-root
radicals on the projected bank. -/
structure CharacteristicDiscFactors where
  tip : ℂ
  numerator : Polynomial ℂ
  denominatorRoots : List ℝ
  denominatorScale : ℂ
  discriminantRoots : List ℝ
  discriminantScale : ℂ

noncomputable def CharacteristicDiscFactors.denominator (d : CharacteristicDiscFactors) (t : ℂ) : ℂ :=
  d.denominatorScale * realFactorRadical d.denominatorRoots (upperDoubleCoverProjection d.tip t)

noncomputable def CharacteristicDiscFactors.radical (d : CharacteristicDiscFactors) (t : ℂ) : ℂ :=
  d.discriminantScale * realFactorRadical d.discriminantRoots (upperDoubleCoverProjection d.tip t) *
    (upperDoubleCoverProjection d.tip t - conj d.tip) * t

noncomputable def CharacteristicDiscFactors.expectedDiscriminant (d : CharacteristicDiscFactors) : Polynomial ℂ :=
  Polynomial.C (d.discriminantScale ^ 2) * realFactorPolynomial d.discriminantRoots *
    (Polynomial.X - Polynomial.C d.tip) * (Polynomial.X - Polynomial.C (conj d.tip))

noncomputable def CharacteristicDiscFactors.denominatorSquare (d : CharacteristicDiscFactors) : Polynomial ℂ :=
  Polynomial.C (d.denominatorScale ^ 2) * realFactorPolynomial d.denominatorRoots

theorem CharacteristicDiscFactors.denominator_sq (d : CharacteristicDiscFactors) (t : ℂ) :
    d.denominator t ^ 2 = d.denominatorSquare.eval (upperDoubleCoverProjection d.tip t) := by
  simp [CharacteristicDiscFactors.denominator, CharacteristicDiscFactors.denominatorSquare,
    mul_pow, realFactorRadical_sq]

theorem CharacteristicDiscFactors.radical_sq (d : CharacteristicDiscFactors)
    {t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    d.radical t ^ 2 = d.expectedDiscriminant.eval (upperDoubleCoverProjection d.tip t) := by
  simp only [CharacteristicDiscFactors.radical, CharacteristicDiscFactors.expectedDiscriminant,
    mul_pow, realFactorRadical_sq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, upperDoubleCoverProjection_branch_factor inside]
  ring

theorem CharacteristicDiscFactors.denominator_ne_zero (d : CharacteristicDiscFactors)
    (above : 0 < d.tip.im) (scale : d.denominatorScale ≠ 0) {t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    d.denominator t ≠ 0 :=
  mul_ne_zero scale (realFactorRadical_ne_zero _ (upperDoubleCoverProjection_im_pos above inside))

theorem CharacteristicDiscFactors.radical_eq_zero_iff (d : CharacteristicDiscFactors)
    (above : 0 < d.tip.im) (scale : d.discriminantScale ≠ 0) {t : ℂ} (inside : t ∈ ball (0 : ℂ) 1) :
    d.radical t = 0 ↔ t = 0 := by
  have upper := upperDoubleCoverProjection_im_pos above inside
  have nonzero : upperDoubleCoverProjection d.tip t - conj d.tip ≠ 0 := by
    intro eq
    have h := congrArg Complex.im (sub_eq_zero.mp eq)
    rw [Complex.conj_im] at h
    linarith
  simp [CharacteristicDiscFactors.radical, scale, realFactorRadical_ne_zero _ upper, nonzero]

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.CharacteristicDiscFactors.radical_sq
