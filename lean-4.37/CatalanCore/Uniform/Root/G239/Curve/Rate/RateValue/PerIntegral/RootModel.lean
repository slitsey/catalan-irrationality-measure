module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.RootExistence
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.FamilyScaledBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.UnitCoordinates
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.PhysicalChart

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

structure RateChartModel (t : NodeParameter) (i : Fin 9) where
  value : ℝ → ℂ
  continuous : Continuous value
  close : ∀ s∈Icc (0:ℝ) 1, ‖value s-inputFunction (rateUnitInput i) s‖≤
    2*thresholdSum (rateUnitThresholds i).residual
  root : ∀ s∈Icc (0:ℝ) 1,
    chartEquation (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4)
      (ratePathPower i) s (value s)=0
  unique : ∀ s∈Icc (0:ℝ) 1, ∀ y : ℂ,
    ‖y-inputFunction (rateUnitInput i) s‖≤1/1000 →
    chartEquation (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4)
      (ratePathPower i) s y=0 → y=value s

noncomputable def RateChartModel.toRatePathRoot {t : NodeParameter} {i : Fin 9}
    (M : RateChartModel t i) : RatePathRoot t i where
  value := M.value
  continuous := M.continuous.continuousOn
  close := by
    intro s hs
    exact (M.close s hs).trans (by linarith [(rateUnit_thresholds i).1])
  physical := by
    intro s hs
    exact (chartEquation_physical_iff t (ratePathSheet i) (ratePathAnchor i) (5/4)
      (by norm_num) (ratePathPower i) (ratePathPower_pos i) s hs (M.value s)).mp
      (M.root s ⟨hs.1.le,hs.2.le⟩)

 theorem exists_rate_chart_model (t : NodeParameter) (i : Fin 9) : Nonempty (RateChartModel t i) := by
  let Q := fun j (s : Icc (0:ℝ) 1) => chartTaylor (familyData t) (ratePathSheet i)
    (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s.val j
  let J := fun s : Icc (0:ℝ) 1 => inputFunction (rateUnitInverse i) s.val
  have hQ (j : ℕ) : Continuous (Q j) :=
    (chartTaylor_continuous _ _ _ _ _ _ j).comp continuous_subtype_val
  have hJ : Continuous J :=
    (((Packed.kernelFunction_continuous (rateUnitInverse i) 0 1).div_const _).comp continuous_subtype_val)
  have hb (s : Icc (0:ℝ) 1) := family_rate_scaled_bounds t (ratePathSheet i)
    (rateUnitAnchor i) rateUnitHeight (ratePathAnchor i) (5/4)
    (rateUnitAnchor_realizes i) (by simpa only [rateUnitHeight] using Continuation.chartHeight_realizes) (ratePathPower i)
    (rateUnitInput i) (rateUnitInverse i) (rateUnit_bits i).1 (rateUnit_bits i).2
    (rateUnitThresholds i) (rateUnit_checked i) s.val s.property
  obtain ⟨δ,hδ,hsize,hzero,hunique⟩ := continuous_rate_quartic_correction
    (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) J (thresholdSum (rateUnitThresholds i).residual)
    (hQ 0) (hQ 1) (hQ 2) (hQ 3) (hQ 4) hJ (rateUnit_thresholds i).1
    (fun s => (hb s).1)
    (fun s => (hb s).2.1.trans (rateUnit_thresholds i).2.1)
    (fun s => (hb s).2.2.1.trans (rateUnit_thresholds i).2.2.1)
    (fun s => (hb s).2.2.2.1.trans (rateUnit_thresholds i).2.2.2.1)
    (fun s => (hb s).2.2.2.2.trans (rateUnit_thresholds i).2.2.2.2)
  let u := fun s : ℝ => inputFunction (rateUnitInput i) s+extendChart δ s
  have hu : Continuous u :=
    ((Packed.kernelFunction_continuous (rateUnitInput i) 0 1).div_const _).add
      (hδ.comp continuous_projIcc)
  have hshift (s : ℝ) (v : ℂ) :
      chartEquation (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) s
        (inputFunction (rateUnitInput i) s+v)=
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 0+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 1*v+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 2*v^2+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 3*v^3+
      chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateUnitInput i) s 4*v^4 := by
    simpa only [chartEquation,chartTaylor,scalar_integer,Int.cast_zero] using
      scalar_shifted_horner unitBases ((s-1/2:ℝ):ℂ) (inputFunction (rateUnitInput i) s) v
        (chartCoefficients (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) s)
        (chartCoefficients_length _ _ _ _ _ _)
  refine ⟨⟨u,hu,?_,?_,?_⟩⟩
  · intro s hs
    simpa [u,extendChart_apply δ s hs] using hsize ⟨s,hs⟩
  · intro s hs
    dsimp [u]
    rw [extendChart_apply δ s hs,hshift]
    exact hzero ⟨s,hs⟩
  · intro s hs y hy hyr
    have hz := hshift s (y-inputFunction (rateUnitInput i) s)
    rw [add_sub_cancel,hyr] at hz
    have he := hunique ⟨s,hs⟩ (y-inputFunction (rateUnitInput i) s) hy hz.symm
    dsimp [u]
    rw [extendChart_apply δ s hs]
    linear_combination he

#print axioms exists_rate_chart_model
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
