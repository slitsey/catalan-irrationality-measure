module

public import CatalanCore.Uniform.Decay.Class.CurveSignDiscTipOrder

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set Metric

/-- A checked one-branch characteristic supplies the analytic projection,
the normalized phase and its primitive. The phase zero is forced by the
flattened discriminant and the checked sign at the marked tip. -/
theorem CharacteristicDiscFactors.phase_and_primitive (d : CharacteristicDiscFactors)
    (above : 0 < d.tip.im) (denScale : d.denominatorScale ≠ 0)
    (discScale : d.discriminantScale ≠ 0)
    (factorization : d.numerator ^ 2 - d.denominatorSquare = d.expectedDiscriminant)
    (anchor : 0 < (d.numerator.eval d.tip / d.denominator 0).re) :
    ∃ F W : ℂ → ℂ,
      F 0 = 0 ∧ W 0 = 0 ∧ analyticOrderAt F 0 = 1 ∧
      AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ W (ball (0 : ℂ) 1) ∧
      (∀ t ∈ ball (0 : ℂ) 1, Complex.cosh (F t) * d.denominator t =
        d.numerator.eval (upperDoubleCoverProjection d.tip t)) ∧
      (∀ t ∈ ball (0 : ℂ) 1, F t = 0 ↔ t = 0) ∧
      ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt W (F t * deriv (upperDoubleCoverProjection d.tip) t) t := by
  let projection := upperDoubleCoverProjection d.tip
  let numerator := fun t => d.numerator.eval (projection t)
  let disc := ball (0 : ℂ) 1
  have zeroIn : (0 : ℂ) ∈ disc := mem_ball_self zero_lt_one
  have projectionDiff (t : ℂ) (ht : t ∈ disc) : DifferentiableAt ℂ projection t :=
    (upperDoubleCoverProjection_hasDerivAt d.tip ht).differentiableAt
  have projectionAnalytic : AnalyticOnNhd ℂ projection disc :=
    (show DifferentiableOn ℂ projection disc from
      fun t ht => (projectionDiff t ht).differentiableWithinAt).analyticOnNhd isOpen_ball
  have numeratorAnalytic : AnalyticOnNhd ℂ numerator disc :=
    (show DifferentiableOn ℂ numerator disc from fun t ht =>
      (d.numerator.differentiableAt.comp t (projectionDiff t ht)).differentiableWithinAt).analyticOnNhd
        isOpen_ball
  have factorDiff (roots : List ℝ) (t : ℂ) (ht : t ∈ disc) :
      DifferentiableAt ℂ (fun z => realFactorRadical roots (projection z)) t :=
    (realFactorRadical_differentiableAt roots (upperDoubleCoverProjection_im_pos above ht)).comp t
      (projectionDiff t ht)
  have denAnalytic : AnalyticOnNhd ℂ d.denominator disc :=
    (show DifferentiableOn ℂ d.denominator disc from fun t ht =>
      ((differentiableAt_const _).mul (factorDiff d.denominatorRoots t ht)).differentiableWithinAt).analyticOnNhd
        isOpen_ball
  have discAnalytic : AnalyticOnNhd ℂ d.radical disc :=
    (show DifferentiableOn ℂ d.radical disc from fun t ht =>
      ((((differentiableAt_const _).mul (factorDiff d.discriminantRoots t ht)).mul
        ((projectionDiff t ht).sub_const _)).mul differentiableAt_id).differentiableWithinAt).analyticOnNhd
          isOpen_ball
  have nonzero (t : ℂ) (ht : t ∈ disc) : d.denominator t ≠ 0 :=
    d.denominator_ne_zero above denScale ht
  have square (t : ℂ) (ht : t ∈ disc) : d.radical t ^ 2 = numerator t ^ 2 - d.denominator t ^ 2 := by
    rw [d.radical_sq ht, d.denominator_sq t, ← factorization]
    simp only [numerator, projection, Polynomial.eval_sub, Polynomial.eval_pow]
  have diagonal : d.radical 0 = 0 := (d.radical_eq_zero_iff above discScale zeroIn).mpr rfl
  have atTip : numerator 0 = d.numerator.eval d.tip := by simp [numerator, projection]
  have ratioSquare : (numerator 0 / d.denominator 0) ^ 2 = (1 : ℂ) ^ 2 := by
    rw [div_pow, one_pow, div_eq_one_iff_eq (pow_ne_zero _ (nonzero 0 zeroIn))]
    have h := square 0 zeroIn
    rw [diagonal, zero_pow (by decide), eq_comm, sub_eq_zero] at h
    exact h
  have anchorOne : Complex.exp 0 = (numerator 0 + d.radical 0) / d.denominator 0 := by
    rw [diagonal, add_zero, Complex.exp_zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ratioSquare with one | negOne
    · exact one.symm
    · rw [← atTip, negOne] at anchor
      norm_num at anchor
  obtain ⟨F, f0, analyticF, phaseDerivative, characteristic⟩ := disk_characteristic_phase (r := 1)
    zero_lt_one numeratorAnalytic denAnalytic discAnalytic nonzero square anchorOne
  obtain ⟨W, w0, analyticW, derivative⟩ := disk_phase_primitive (c := 0) (initial := 0)
    analyticF projectionAnalytic
  have derivativeAtTip : deriv F 0 ≠ 0 := by
    rw [(phaseDerivative 0 zeroIn).deriv]
    exact div_ne_zero (d.logArgument_deriv_ne_zero above denScale discScale)
      (fun zero => Complex.exp_ne_zero 0 (anchorOne.trans zero))
  have phaseOrder := (analyticF 0 zeroIn).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    f0 derivativeAtTip
  refine ⟨F, W, f0, w0, phaseOrder, analyticF, analyticW, characteristic, ?_, derivative⟩
  intro t ht
  constructor
  · intro zero
    have c := characteristic t ht
    rw [zero, Complex.cosh_zero, one_mul] at c
    have rad := square t ht
    rw [← c, sub_self] at rad
    apply (d.radical_eq_zero_iff above discScale ht).mp
    by_contra nonzeroRadical
    exact pow_ne_zero 2 nonzeroRadical rad
  · rintro rfl
    exact f0

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.CharacteristicDiscFactors.phase_and_primitive
