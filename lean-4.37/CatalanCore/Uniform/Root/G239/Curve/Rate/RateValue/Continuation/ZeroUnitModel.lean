module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.UnitModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ZeroChartProof
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct
noncomputable def zeroModel (t : NodeParameter) :
    ChartRootModel (familyData t) 3 0 (5/4) 2 Arithmetic.Z3.approximation :=
  chartRootModel (familyData t) 3 0 (5/4) 2 Arithmetic.Z3.approximation
    (family_chart_newton t 3 (Poly.constant (0,0)) (Poly.constant (5,0) ⟨2,0,0,0⟩)
      0 (5/4) (by simpa using realizes_zero unitBases 2048) chartHeight_realizes
      2 Arithmetic.Z3.approximation Arithmetic.Z3.inverse rfl rfl Arithmetic.Z3.thresholds
      Arithmetic.Z3.checked (by norm_num [thresholdConditions,thresholdSum,Arithmetic.Z3.thresholds]))

noncomputable def zeroChartRoot (t : NodeParameter) : ZeroChartRoot t :=
  zeroChartRootOfModel t (zeroModel t)

#print axioms zeroModel
#print axioms zeroChartRoot
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
