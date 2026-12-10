module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.RootModel
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem RatePathRoot.eq_chart_model {t : NodeParameter} {i : Fin 9}
    (R : RatePathRoot t i) (M : RateChartModel t i) :
    ∀ s∈Icc (0:ℝ) 1, R.value s=M.value s := by
  have he (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : R.value s=M.value s := by
    apply M.unique s ⟨hs.1.le,hs.2.le⟩ _ (R.close s ⟨hs.1.le,hs.2.le⟩)
    exact (chartEquation_physical_iff t (ratePathSheet i) (ratePathAnchor i) (5/4)
      (by norm_num) (ratePathPower i) (ratePathPower_pos i) s hs (R.value s)).mpr (R.physical s hs)
  have hc : IsClosed {s : ℝ | s∈Icc (0:ℝ) 1 ∧ R.value s=M.value s} :=
    isClosed_Icc.isClosed_eq R.continuous M.continuous.continuousOn
  have hsub : Ioo (0:ℝ) 1⊆{s : ℝ | s∈Icc (0:ℝ) 1 ∧ R.value s=M.value s} :=
    fun s hs => ⟨⟨hs.1.le,hs.2.le⟩,he s hs⟩
  have hcl := closure_minimal hsub hc
  have hecl : closure (Ioo (0:ℝ) 1)=Icc (0:ℝ) 1 := by simp
  rw [hecl] at hcl
  exact fun s hs => (hcl hs).2

theorem RatePathRoot.correction_properties {t : NodeParameter} {i : Fin 9}
    (R : RatePathRoot t i) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ‖R.value s-inputFunction (rateUnitInput i) s‖≤2*thresholdSum (rateUnitThresholds i).residual ∧
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 0+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 1*
        (R.value s-inputFunction (rateUnitInput i) s)+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 2*
        (R.value s-inputFunction (rateUnitInput i) s)^2+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 3*
        (R.value s-inputFunction (rateUnitInput i) s)^3+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 4*
        (R.value s-inputFunction (rateUnitInput i) s)^4=0 := by
  obtain ⟨M⟩ := exists_rate_chart_model t i
  have he := R.eq_chart_model M s hs
  refine ⟨?_,?_⟩
  · rw [he]
    exact M.close s hs
  · have hq : chartEquation (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) s (R.value s)=0 := by
      rw [he]
      exact M.root s hs
    have hshift := scalar_shifted_horner unitBases ((s-1/2:ℝ):ℂ) (inputFunction (rateUnitInput i) s)
      (R.value s-inputFunction (rateUnitInput i) s)
      (chartCoefficients (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) s)
      (chartCoefficients_length _ _ _ _ _ _)
    have hn : inputFunction (rateUnitInput i) s+(R.value s-inputFunction (rateUnitInput i) s)=R.value s := by ring
    rw [hn] at hshift
    change chartEquation (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) s (R.value s)=_ at hshift
    rw [hq] at hshift
    simpa only [chartTaylor,scalar_integer,Int.cast_zero] using hshift.symm

#print axioms RatePathRoot.correction_properties
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
