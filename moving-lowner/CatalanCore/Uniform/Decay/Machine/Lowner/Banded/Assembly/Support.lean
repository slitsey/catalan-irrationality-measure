module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.UpperArcBall
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open LownerSheet
open scoped ComplexConjugate

 theorem arc_real_symmetric (γ : ℝ → ℂ) (a b : ℝ) (ν : Measure ℂ)
    (hreal : ∀ᵐ z ∂ν,z.im=0) :
    (Energy.arcPair γ a b+ν).map conj=Energy.arcPair γ a b+ν := by
  have hν : ν.map conj=ν := by
    calc
      _ = ν.map id := Measure.map_congr (hreal.mono (fun z hz => by
        apply Complex.ext <;> simp [hz]))
      _ = _ := Measure.map_id
  rw [Measure.map_add _ _ Complex.continuous_conj.measurable,arcPair_symmetric,hν]

 theorem clocked_pair_upper_support {leg : AnalyticLeg} {ξ η J : ℝ} {W : ℂ → ℂ}
    (clock : ClockedLift leg ξ η W) (hJ : leg.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    {γ : ℝ → ℂ} (hm : Measurable γ) {a b : ℝ} (hcont : ContinuousOn γ (Icc a b))
    (hc : clock.clock 1=b-a)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1,γ (b-clock.clock t)=leg.γ (t:ℂ))
    (ν : Measure ℂ) (hreal : ∀ᵐ z ∂ν,z.im=0) :
    ∀ z ∈ (Energy.arcPair γ a b+ν).support,0<z.im → z ∈ leg.range := by
  have hupper := upperArc_support hm hcont
  have hnonnegative : ∀ z ∈ leg.range,0≤z.im := fun z hz => leg_range_nonnegative leg hJ hup hz
  have hlower : ((Energy.upperArc γ a b).map conj).support ⊆ {z : ℂ | z.im≤0} := by
    apply Measure.support_subset_of_isClosed (isClosed_le Complex.continuous_im continuous_const)
    apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable
      (isClosed_le Complex.continuous_im continuous_const).measurableSet).mpr
    filter_upwards [clock.upperArc_ae_carrier hm hc hγ] with z hz
    change -z.im≤0
    exact neg_nonpos.mpr (hnonnegative z hz)
  have hν : ν.support ⊆ {z : ℂ | z.im≤0} := by
    apply Measure.support_subset_of_isClosed (isClosed_le Complex.continuous_im continuous_const)
    exact hreal.mono (fun z hz => hz.le)
  intro z hz hi
  change z ∈ (Energy.upperArc γ a b+(Energy.upperArc γ a b).map conj+ν).support at hz
  rw [Measure.support_add,Measure.support_add] at hz
  rcases hz with (hz|hz)|hz
  · obtain ⟨t,ht,rfl⟩ := hupper hz
    exact clock.upperArc_range hc hγ t ht
  · exact (not_lt_of_ge (hlower hz) hi).elim
  · exact (not_lt_of_ge (hν hz) hi).elim
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.arc_real_symmetric
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.clocked_pair_upper_support


