module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology

/-- A continuous function whose right derivative has a finite limit has that
one-sided derivative at the endpoint. -/
theorem hasDerivWithinAt_endpoint_of_tendsto {f d : ℝ → ℝ} {v : ℝ}
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), HasDerivAt f (d t) t)
    (hlim : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    HasDerivWithinAt f v (Ici 0) 0 := by
  have hfa : Tendsto (fun t => f t - f 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hc.mono Ioi_subset_Ici_self).tendsto.sub_const (f 0)
  have hga : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hratio := HasDerivAt.lhopital_zero_nhdsGT
    (hd.mono fun t ht => ht.sub_const (f 0))
    (Filter.Eventually.of_forall fun t : ℝ => hasDerivAt_id t)
    (Filter.Eventually.of_forall fun _ : ℝ => (by norm_num : (1 : ℝ) ≠ 0))
    hfa hga (show Tendsto (fun t => d t / 1) (𝓝[>] (0 : ℝ)) (𝓝 v) by simpa using hlim)
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mpr
  have hslope : slope f (0 : ℝ) = (fun t : ℝ => (f t - f 0) / t) := by
    ext t
    simp [slope_def_field, sub_zero]
  simpa only [hslope, id_eq] using hratio

end CatalanCore.Uniform.Decay.Machine.RH


