module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartRoots
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfDefs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ZeroLimit
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.MiddleDisc
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open Complex Set Filter Topology
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

@[simp] theorem zeroReference_eq (z : ℂ) : Source.physicalReference 3 z=zeroReference z := by
  simp [Source.physicalReference,zeroReference]

@[simp] theorem zeroPhysical_eq (u : ℝ → ℂ) (s : ℝ) :
    chartPhysical 3 0 (5/4) 2 u s=zeroPhysical u s := by
  simp [chartPhysical,zeroPhysical]

theorem zeroInput_eq : inputFunction Arithmetic.Z3.approximation=zeroApprox := rfl

noncomputable def zeroChartRootOfModel (t : NodeParameter)
    (M : ChartRootModel (familyData t) 3 0 (5/4) 2 Arithmetic.Z3.approximation) : ZeroChartRoot t := by
  refine ⟨M.value,M.continuous.continuousOn,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    simpa only [zeroInput_eq] using (M.close s hs).le
  · intro s hs
    simpa only [zeroPhysical_eq] using M.physical (by norm_num) (by norm_num) s hs
  · simpa only [show chartPhysical 3 0 (5/4) 2 M.value=zeroPhysical M.value from funext (zeroPhysical_eq M.value)] using
      chartPhysical_continuousOn 3 0 (5/4) (by norm_num) 2 M.value M.continuous
  · simpa [infinityMark] using chartPhysical_infinity 3 0 (5/4) (by norm_num) 2 (by norm_num)
      M.value M.continuous
  · simpa only [zeroPhysical_eq] using chartPhysical_zero_limit (5/4) (by norm_num) 2 (by norm_num)
      M.value M.continuous
  · intro s hs y hy hc
    apply M.physical_unique (by norm_num) (by norm_num) s hs y hy
    simpa only [zeroReference_eq,zeroInput_eq,show 2*2=4 from rfl] using hc
  · have hh := M.middle_error
    simp only [zeroPhysical_eq,zeroInput_eq] at hh
    change ‖zeroPhysical M.value (1/2)-zeroPhysical zeroApprox (1/2)‖≤1/1000000
    exact hh.trans (by norm_num)
  · intro y hy hc
    have hp : infinityPath 0 (5/4) 2 (1/2)=(5/4:ℂ)*I := by norm_num [infinityPath]; ring
    have hq : (familyData t).G y (infinityPath 0 (5/4) 2 (1/2))=0 := by simpa only [hp] using hy
    have hh := M.middle_unique (by norm_num) (by norm_num) (by norm_num) y hq
      (by simpa only [zeroPhysical_eq,zeroInput_eq,zeroMiddleCentre] using hc)
    simpa only [zeroPhysical_eq] using hh
#print axioms zeroChartRootOfModel
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
