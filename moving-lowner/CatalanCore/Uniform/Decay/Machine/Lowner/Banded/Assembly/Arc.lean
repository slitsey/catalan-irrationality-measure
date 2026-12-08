module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.MeasureCarrier
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ClockUpperArc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open LownerSheet
open scoped ComplexConjugate

/-- Clock synchronization identifies both halves of the actual arc charge,
including stationary endpoints. -/
theorem clocked_pair_cauchy {leg : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (clock : ClockedLift leg ξ η W) {γ : ℝ → ℂ} (hm : Measurable γ) {a b : ℝ}
    (hab : a≤b) (hc : clock.clock 1=b-a)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1,γ (b-clock.clock t)=leg.γ (t:ℂ))
    [IsFiniteMeasure (Energy.upperArc γ a b)]
    [IsFiniteMeasure ((Energy.upperArc γ a b).map conj)]
    {K : Set ℂ} (hK : IsClosed K) (hleg : leg.range ⊆ K)
    (hreflect : (reflectLeg leg).range ⊆ K) {z : ℂ} (hz : z ∉ K) :
    legTransform leg (fun τ => clock.p τ/(Real.pi:ℂ)) z+
      legTransform (reflectLeg leg) (conjugateFunction (fun τ => clock.p τ/(Real.pi:ℂ))) z=
      cauchyTransform (Energy.arcPair γ a b) z := by
  have hupper := clock.upperArc_ae_carrier hm hc hγ
  have hlower : ∀ᵐ s ∂(Energy.upperArc γ a b).map conj,s ∈ K := by
    apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable hK.measurableSet).mpr
    filter_upwards [hupper] with s hs
    apply hreflect
    rw [reflectLeg_range]
    exact ⟨s,hs,rfl⟩
  rw [clock.transform_eq_upperArc hm hab hc hγ,clock.reflected_transform_eq_upperArc hm hab hc hγ,
    Energy.arcPair,cauchyTransform_add _ _ z
      (cauchy_kernel_integrable hK (hupper.mono (fun s hs => hleg hs)) hz)
      (cauchy_kernel_integrable hK hlower hz)]

 theorem clocked_pair_carrier {leg : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (clock : ClockedLift leg ξ η W) {γ : ℝ → ℂ} (hm : Measurable γ) {a b : ℝ}
    (hc : clock.clock 1=b-a)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1,γ (b-clock.clock t)=leg.γ (t:ℂ)) :
    ∀ᵐ z ∂Energy.arcPair γ a b,z ∈ leg.range ∨ conj z ∈ leg.range := by
  have hupper := clock.upperArc_ae_carrier hm hc hγ
  apply ae_add_measure_iff.mpr
  refine ⟨hupper.mono (fun z hz => Or.inl hz),?_⟩
  have hset : MeasurableSet {z : ℂ | z ∈ leg.range ∨ conj z ∈ leg.range} :=
    leg.isCompact_range.measurableSet.union
      (leg.isCompact_range.measurableSet.preimage Complex.continuous_conj.measurable)
  apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable hset).mpr
  filter_upwards [hupper] with z hz
  exact Or.inr (by simpa using hz)
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.clocked_pair_cauchy
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.clocked_pair_carrier
