module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PositiveChange

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

theorem image_neg_Ioi (a : ℝ) : (fun z : ℝ => -z) '' Ioi a = Iio (-a) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact neg_lt_neg hu
  · intro hz
    exact ⟨-z, by change z < -a at hz; change a < -z; linarith, neg_neg z⟩

theorem integral_negative_source (F : ℝ → ℂ) :
    (∫ z in Iio (0 : ℝ), F z) = ∫ z in Ioi (0 : ℝ), F (-z) := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun (z : ℝ) (_ : z ∈ Ioi (0 : ℝ)) => (hasDerivAt_id z).neg.hasDerivWithinAt)
    (neg_injective.injOn : Set.InjOn (fun z : ℝ => -z) (Ioi (0 : ℝ))) F
  change (∫ x in (fun y : ℝ => -y) '' Ioi (0 : ℝ), F x) =
    ∫ x in Ioi (0 : ℝ), |(-1 : ℝ)| • F (-x) at hh
  simpa only [image_neg_Ioi, neg_zero, abs_neg, abs_one, one_smul] using hh

theorem integrable_negative_source {F : ℝ → ℂ} (hF : IntegrableOn F (Iio (0 : ℝ))) :
    IntegrableOn (fun z : ℝ => F (-z)) (Ioi (0 : ℝ)) := by
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun (z : ℝ) (_ : z ∈ Ioi (0 : ℝ)) => (hasDerivAt_id z).neg.hasDerivWithinAt)
    (neg_injective.injOn : Set.InjOn (fun z : ℝ => -z) (Ioi (0 : ℝ))) F
  change IntegrableOn F ((fun y : ℝ => -y) '' Ioi (0 : ℝ)) ↔
    IntegrableOn (fun x : ℝ => |(-1 : ℝ)| • F (-x)) (Ioi (0 : ℝ)) at hh
  simp only [image_neg_Ioi, neg_zero, abs_neg, abs_one, one_smul] at hh
  exact hh.mp hF

theorem integral_negativePushforward {F : ℝ → ℂ} (hF : IntegrableOn F (Iio (0 : ℝ))) :
    (∫ z in Iio (0 : ℝ), F z) =
      ∫ u in Ioi (1 : ℝ), positivePushforward (fun z => F (-z)) u := by
  rw [integral_negative_source]
  exact integral_positivePushforward (integrable_negative_source hF)

theorem integral_split_source {F : ℝ → ℂ} (hF : Integrable F) :
    (∫ z : ℝ, F z) =
      (∫ u in Ioi (1 : ℝ), positivePushforward F u) +
      ∫ u in Ioi (1 : ℝ), positivePushforward (fun z => F (-z)) u := by
  have hh := integral_add_compl measurableSet_Ioi hF (s := Ioi (0 : ℝ))
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at hh
  rw [← hh, integral_positivePushforward hF.integrableOn,
    integral_negativePushforward hF.integrableOn]

#print axioms integral_negativePushforward

end CatalanCore.Uniform.Decay.Machine.RH.Beta
