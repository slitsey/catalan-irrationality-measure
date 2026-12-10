module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.RootModel
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Continuation Set

theorem RateChartModel.physical {t : NodeParameter} {i : Fin 9} (M : RateChartModel t i)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    (familyData t).G (chartPhysical (ratePathSheet i) (ratePathAnchor i) (5/4)
      (ratePathPower i) M.value s) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=0 :=
  M.toRatePathRoot.physical s hs

namespace PathRootProof
noncomputable def rateModel (t : NodeParameter) (i : Fin 9) : RateChartModel t i :=
  Classical.choice (exists_rate_chart_model t i)
end PathRootProof
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
