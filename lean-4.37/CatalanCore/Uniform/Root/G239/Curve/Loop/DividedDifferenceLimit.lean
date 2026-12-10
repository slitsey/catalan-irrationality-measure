module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.DividedDifference
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Filter Topology

theorem dividedDifference_tendsto_of_ne {T : Type*} {l : Filter T}
    (f : ℂ → ℂ) (g : T → ℂ) {z w : ℂ} (hz : z≠w)
    (hf : Tendsto (fun t => f (g t)) l (𝓝 (f z))) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun t => dividedDifference f w (g t)) l (𝓝 (dividedDifference f w z)) := by
  have hh := (hf.sub_const (f w)).div (hg.sub_const w) (sub_ne_zero.mpr hz)
  rw [dividedDifference,Function.update_of_ne hz]
  apply hh.congr'
  filter_upwards [hg.eventually (eventually_ne_nhds hz)] with t ht
  simp only [dividedDifference,Function.update_of_ne ht,Pi.div_apply]

#print axioms dividedDifference_tendsto_of_ne
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
