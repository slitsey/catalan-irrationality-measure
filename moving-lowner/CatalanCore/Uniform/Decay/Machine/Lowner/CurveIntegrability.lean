module
public import CatalanCore.Uniform.Decay.Machine.Lowner.CurveFTC
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory

theorem locallyLipschitz_intervalIntegrable {γ : ℝ → ℂ} {f : ℂ → ℂ} {a b : ℝ}
    (hγ : LocallyLipschitzOn (uIcc a b) γ) (hf : ContinuousOn f (γ '' uIcc a b)) :
    IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hi := complex_ac_intervalIntegrable_deriv hK.absolutelyContinuousOnInterval
  exact hi.continuousOn_mul (hf.comp hγ.continuousOn (mapsTo_image _ _))

end CatalanCore.Uniform.Decay.Machine.Lowner
