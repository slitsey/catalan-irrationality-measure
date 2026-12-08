module

public import CatalanCore.Uniform.Decay.Class.CurveSignDiscFactors
public import Mathlib.Analysis.Analytic.Order

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set Filter Metric
open scoped ComplexConjugate Topology

/-- The ramified disc projection has a simple zero of its derivative. -/
theorem upperDoubleCoverProjection_deriv_order_at_zero {a : ℂ} (above : 0 < a.im) :
    analyticOrderAt (deriv (upperDoubleCoverProjection a)) 0 = 1 := by
  let H := fun t : ℂ => 2 * (a - conj a) / (1 - t ^ 2) ^ 2
  have nonzero : a - conj a ≠ 0 := by
    intro equal
    have imag := congrArg Complex.im (sub_eq_zero.mp equal)
    rw [Complex.conj_im] at imag
    linarith
  have analyticH : AnalyticAt ℂ H 0 := by
    unfold H
    exact analyticAt_const.div (by fun_prop) (by norm_num)
  have H0 : H 0 ≠ 0 := by simp [H, nonzero]
  have orderH : analyticOrderAt H 0 = 0 := analyticH.analyticOrderAt_eq_zero.mpr H0
  have orderId : analyticOrderAt (id : ℂ → ℂ) 0 = 1 :=
    analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
  have normalized : deriv (upperDoubleCoverProjection a) =ᶠ[𝓝 (0 : ℂ)] (id * H) := by
    have near : ∀ᶠ t : ℂ in 𝓝 0, t ∈ ball (0 : ℂ) 1 :=
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    filter_upwards [near] with t ht
    rw [(upperDoubleCoverProjection_hasDerivAt a ht).deriv]
    simp only [Pi.mul_apply, id_eq, H, mul_div_assoc]
    ring
  rw [analyticOrderAt_congr normalized, analyticOrderAt_mul analyticAt_id analyticH, orderId, orderH, add_zero]

/-- At the marked tip only the normalized discriminant radical contributes
to the derivative of the logarithm's argument. Its coefficient is nonzero. -/
theorem CharacteristicDiscFactors.logArgument_deriv_ne_zero (d : CharacteristicDiscFactors)
    (above : 0 < d.tip.im) (denScale : d.denominatorScale ≠ 0)
    (discScale : d.discriminantScale ≠ 0) :
    deriv (fun t => (d.numerator.eval (upperDoubleCoverProjection d.tip t) + d.radical t) /
      d.denominator t) 0 ≠ 0 := by
  let Z := upperDoubleCoverProjection d.tip
  let N := fun t => d.numerator.eval (Z t)
  let A := fun t => d.discriminantScale * realFactorRadical d.discriminantRoots (Z t) * (Z t - conj d.tip)
  have inside : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hZ : HasDerivAt Z 0 0 := by
    simpa [Z] using upperDoubleCoverProjection_hasDerivAt d.tip inside
  have atZ : Z 0 = d.tip := upperDoubleCoverProjection_zero d.tip
  have upper : 0 < (Z 0).im := atZ.symm ▸ above
  have diff (roots : List ℝ) :
      DifferentiableAt ℂ (fun t => realFactorRadical roots (Z t)) 0 :=
    (realFactorRadical_differentiableAt roots upper).comp 0 hZ.differentiableAt
  have D : DifferentiableAt ℂ A 0 :=
    ((differentiableAt_const _).mul (diff _)).mul (hZ.differentiableAt.sub_const _)
  have A0 : A 0 ≠ 0 := by
    have gap : Z 0 - conj d.tip ≠ 0 := by
      intro equal
      have imag := congrArg Complex.im (sub_eq_zero.mp equal)
      rw [Complex.conj_im] at imag
      linarith
    exact mul_ne_zero (mul_ne_zero discScale (realFactorRadical_ne_zero _ upper)) gap
  have numerator : HasDerivAt N 0 0 := by
    simpa only [N, Function.comp_def, mul_zero] using
      (d.numerator.differentiableAt (x := Z 0)).hasDerivAt.comp 0 hZ
  have denOuter : DifferentiableAt ℂ (fun z => d.denominatorScale * realFactorRadical d.denominatorRoots z) (Z 0) :=
    (differentiableAt_const _).mul (realFactorRadical_differentiableAt _ upper)
  have denominator : HasDerivAt d.denominator 0 0 := by
    change HasDerivAt (fun t => d.denominatorScale * realFactorRadical d.denominatorRoots (Z t)) 0 0
    simpa only [Function.comp_def, mul_zero] using denOuter.hasDerivAt.comp 0 hZ
  have radical : HasDerivAt d.radical (A 0) 0 := by
    change HasDerivAt (fun t => A t * t) (A 0) 0
    simpa only [mul_zero, mul_one, zero_add] using HasDerivAt.fun_mul D.hasDerivAt (hasDerivAt_id' (0 : ℂ))
  have nonzero := d.denominator_ne_zero above denScale inside
  have reading : HasDerivAt (fun t => (N t + d.radical t) / d.denominator t)
      (((0 + A 0) * d.denominator 0 - (N 0 + d.radical 0) * 0) / d.denominator 0 ^ 2) 0 :=
    HasDerivAt.fun_div (HasDerivAt.add numerator radical) denominator nonzero
  have deriv_nonzero : deriv (fun t => (N t + d.radical t) / d.denominator t) 0 ≠ 0 := by
    rw [reading.deriv]
    simp only [zero_add, mul_zero, sub_zero]
    exact div_ne_zero (mul_ne_zero A0 nonzero) (pow_ne_zero _ nonzero)
  exact deriv_nonzero

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.CharacteristicDiscFactors.logArgument_deriv_ne_zero
