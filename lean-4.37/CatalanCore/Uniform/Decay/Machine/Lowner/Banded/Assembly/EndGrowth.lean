module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.GrowthEnd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Closed
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.RealTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcSystem
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open LownerSheet CoverAux
open scoped ComplexConjugate

 theorem cover_field_endGrowth {ι : Type} [Fintype ι] (S : LegSystem ι)
    (d : Data) (h : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper,Complex.exp (Θ w)=d.phaseExp w)
    (leg : AnalyticLeg) (J : ℝ) (ha : leg.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I)
    (hJ : leg.γ 1=(J:ℂ)) (hcarrier : leg.range ⊆ S.supp)
    (hreflect : (reflectLeg leg).range ⊆ S.supp)
    (hG : ContinuousOn (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ))) S.suppᶜ)
    (a : ℂ) : EndGrowth S
      (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ))) a := by
  apply Band.endGrowth_of_phase_branches S d h hu hΘ hexp hG Real.pi_pos.le _ a
  intro z hz hzi
  have hfold : foldUpper z ∉ leg.range := by
    intro hh
    apply hz
    by_cases hi : 0≤z.im
    · rw [foldUpper_eq hi] at hh
      exact hcarrier hh
    · rw [foldUpper_eq_conj (lt_of_not_ge hi)] at hh
      apply hreflect
      rw [reflectLeg_range]
      exact ⟨conj z,hh,by simp⟩
  have hi : 0<(foldUpper z).im := abs_pos.mpr hzi
  let w := sheet leg d.ξ d.η J (foldUpper z)
  have hw : w ∈ upper := sheet_upper leg h.η_pos ha hJ hfold hi
  refine ⟨w,hw,?_,?_⟩
  · have hp : d.z w=foldUpper z := sheet_projection leg h.η_pos.ne' ha hJ hfold
    by_cases hzpos : 0≤z.im
    · exact Or.inl (hp.trans (foldUpper_eq hzpos))
    · exact Or.inr (hp.trans (foldUpper_eq_conj (lt_of_not_ge hzpos)))
  · rw [norm_reflectedField]
    change ‖Band.continuedPotential Θ w-(Real.pi:ℂ)*I‖≤Real.pi+‖Θ w‖
    rw [Band.continuedPotential_eq hΘ.continuousOn hw]
    have hp : ‖(Real.pi:ℂ)*I‖=Real.pi := by simp [norm_mul,abs_of_pos Real.pi_pos]
    calc
      _ ≤ ‖Θ w‖+‖(Real.pi:ℂ)*I‖ := norm_sub_le _ _
      _ = _ := by rw [hp,add_comm]
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.cover_field_endGrowth

