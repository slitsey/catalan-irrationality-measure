module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.SourceCauchy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

theorem integral_negative_ray (F : ℝ → ℂ) (a : ℝ) :
    (∫ z in Iio (-a), F z) = ∫ z in Ioi a, F (-z) := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun (z : ℝ) (_ : z ∈ Ioi a) => (hasDerivAt_id z).neg.hasDerivWithinAt)
    (neg_injective.injOn : Set.InjOn (fun z : ℝ => -z) (Ioi a)) F
  change (∫ x in (fun y : ℝ => -y) '' Ioi a, F x) =
    ∫ x in Ioi a, |(-1 : ℝ)| • F (-x) at hh
  simpa only [image_neg_Ioi, abs_neg, abs_one, one_smul] using hh

theorem integrable_negative_ray_iff (F : ℝ → ℂ) (a : ℝ) :
    IntegrableOn F (Iio (-a)) ↔ IntegrableOn (fun z => F (-z)) (Ioi a) := by
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun (z : ℝ) (_ : z ∈ Ioi a) => (hasDerivAt_id z).neg.hasDerivWithinAt)
    (neg_injective.injOn : Set.InjOn (fun z : ℝ => -z) (Ioi a)) F
  change IntegrableOn F ((fun y : ℝ => -y) '' Ioi a) ↔
    IntegrableOn (fun x : ℝ => |(-1 : ℝ)| • F (-x)) (Ioi a) at hh
  simpa only [image_neg_Ioi, abs_neg, abs_one, one_smul] using hh

noncomputable def exteriorDensity (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (positivePushforward F) u +
    (Iio (-1 : ℝ)).indicator (fun v => positivePushforward (fun z => F (-z)) (-v)) u

theorem integrable_exteriorDensity {F : ℝ → ℂ} (hF : Integrable F) :
    Integrable (exteriorDensity F) := by
  have hp := integrableOn_positivePushforward hF.integrableOn
  have hn := integrableOn_positivePushforward (integrable_negative_source hF.integrableOn)
  have hn' : IntegrableOn (fun v => positivePushforward (fun z => F (-z)) (-v)) (Iio (-1 : ℝ)) := by
    apply (integrable_negative_ray_iff _ 1).mpr
    simpa only [neg_neg] using hn
  exact (integrable_indicator_iff measurableSet_Ioi).mpr hp |>.add
    ((integrable_indicator_iff measurableSet_Iio).mpr hn')

theorem cauchy_exteriorDensity {F : ℝ → ℂ} (hF : Integrable F) {z : ℂ}
    (hz : z.im ≠ 0) :
    cauchy (exteriorDensity F) z = ∫ s : ℝ, F s * ((tau s : ℂ) - z)⁻¹ := by
  have hp := integrableOn_positivePushforward hF.integrableOn
  have hn := integrableOn_positivePushforward (integrable_negative_source hF.integrableOn)
  have hn' : IntegrableOn (fun v => positivePushforward (fun s => F (-s)) (-v)) (Iio (-1 : ℝ)) := by
    apply (integrable_negative_ray_iff _ 1).mpr
    simpa only [neg_neg] using hn
  have hpi := (integrable_indicator_iff measurableSet_Ioi).mpr hp
  have hni := (integrable_indicator_iff measurableSet_Iio).mpr hn'
  rw [cauchy, show (fun x => exteriorDensity F x * ((x : ℂ) - z)⁻¹) =
    (fun x => (Ioi (1 : ℝ)).indicator (positivePushforward F) x * ((x : ℂ) - z)⁻¹ +
      (Iio (-1 : ℝ)).indicator (fun v => positivePushforward (fun s => F (-s)) (-v)) x * ((x : ℂ) - z)⁻¹) from
      funext (fun x => add_mul _ _ _),
    integral_add (integrable_cauchy hpi hz) (integrable_cauchy hni hz)]
  have hmul (S : Set ℝ) (f : ℝ → ℂ) :
      (fun x : ℝ => S.indicator f x * ((x : ℂ) - z)⁻¹) =
        S.indicator (fun x : ℝ => f x * ((x : ℂ) - z)⁻¹) := by
    classical
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hmul, hmul, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio]
  rw [integral_negative_ray, integral_tauCauchy hF hz]
  simp only [neg_neg, Complex.ofReal_neg]

#print axioms cauchy_exteriorDensity

end CatalanCore.Uniform.Decay.Machine.RH.Beta
