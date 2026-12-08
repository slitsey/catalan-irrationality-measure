module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Exponential
public import CatalanCore.Uniform.Decay.Machine.CauchyRep
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

noncomputable def arcLog (L : AnalyticLeg) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, deriv L.γ (t : ℂ) / (L.γ (t : ℂ) - z)

theorem arcLog_eq_neg_transform (L : AnalyticLeg) :
    arcLog L = fun z => -legTransform L (deriv L.γ) z := by
  funext z
  unfold arcLog legTransform
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  change deriv L.γ (t : ℂ) / (L.γ (t : ℂ) - z) = -(deriv L.γ (t : ℂ) / (z - L.γ (t : ℂ)))
  rw [show L.γ (t : ℂ) - z = -(z - L.γ (t : ℂ)) by ring, div_neg]

theorem exp_arcLog (L : AnalyticLeg) {z : ℂ} (hz : z ∉ L.range) :
    Complex.exp (arcLog L z) = (L.γ 1 - z) / (L.γ 0 - z) := by
  apply exp_integral_log_derivative (by norm_num : (0 : ℝ) ≤ 1)
  · intro t ht
    exact (L.hasStrictDerivAt ht).hasDerivAt.comp_ofReal
  · intro t ht
    exact (L.continuousAt_deriv ht).comp Complex.continuous_ofReal.continuousAt
  · intro t ht he
    exact hz ⟨t, ht, he⟩
  · intro t ht
    let U : Set ℝ := Complex.ofReal ⁻¹' L.W
    have hU : IsOpen U := L.isOpen_W.preimage Complex.continuous_ofReal
    have htU : t ∈ U := L.Icc_subset t ht
    have hc : ContinuousOn (fun s : ℝ => L.γ (s : ℂ)) U :=
      L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun s hs => hs)
    have hv : ContinuousOn (fun s : ℝ => deriv L.γ (s : ℂ)) U :=
      L.analyticOnNhd.deriv.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun s hs => hs)
    have hm : AEStronglyMeasurable
        (fun s : ℝ => deriv L.γ (s : ℂ) / (L.γ (s : ℂ) - z)) (volume.restrict U) :=
      ((hv.aestronglyMeasurable hU.measurableSet).aemeasurable.div
        ((hc.aestronglyMeasurable hU.measurableSet).aemeasurable.sub_const z)).aestronglyMeasurable
    exact ⟨U, hU.mem_nhds htU, hm⟩

theorem arcLog_differentiableAt (L : AnalyticLeg) {z : ℂ} (hz : z ∉ L.range) :
    DifferentiableAt ℂ (arcLog L) z := by
  rw [arcLog_eq_neg_transform]
  exact (legTransform_differentiableAt L L.analyticOnNhd.deriv.differentiableOn hz).neg

/-- The two analytic continuations of the arc logarithm differ by 2πi. -/
theorem arcLog_sheets (L : AnalyticLeg) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (V : Set ℂ) (Ep Em : ℂ → ℂ), IsOpen V ∧ (t : ℂ) ∈ V ∧ V ⊆ L.W ∧
      (∀ τ ∈ V, deriv L.γ τ ≠ 0) ∧
      DifferentiableOn ℂ Ep (L.γ '' V) ∧ DifferentiableOn ℂ Em (L.γ '' V) ∧
      (∀ τ ∈ V, 0 < τ.im → arcLog L (L.γ τ) = Ep (L.γ τ)) ∧
      (∀ τ ∈ V, τ.im < 0 → arcLog L (L.γ τ) = Em (L.γ τ)) ∧
      ∀ τ ∈ V, Ep (L.γ τ) - Em (L.γ τ) = 2 * (Real.pi : ℂ) * I := by
  obtain ⟨V, Tp, Tm, hV, htV, hVW, hinj, hder, hopen, hdp, hdm, hp, hm, hj, hreal⟩ :=
    plemelj L L.analyticOnNhd.deriv.differentiableOn ht
  refine ⟨V, -Tp, -Tm, hV, htV, hVW, hder, hdp.neg, hdm.neg, ?_, ?_, ?_⟩
  · intro τ hτ hi
    rw [arcLog_eq_neg_transform]
    change -legTransform L (deriv L.γ) (L.γ τ) = -Tp (L.γ τ)
    rw [hp τ hτ hi]
  · intro τ hτ hi
    rw [arcLog_eq_neg_transform]
    change -legTransform L (deriv L.γ) (L.γ τ) = -Tm (L.γ τ)
    rw [hm τ hτ hi]
  · intro τ hτ
    have he := hj τ hτ
    rw [div_self (hder τ hτ)] at he
    change -Tp (L.γ τ) - -Tm (L.γ τ) = _
    linear_combination -he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.exp_arcLog
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.arcLog_sheets
