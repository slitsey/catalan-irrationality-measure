module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.RealBounds

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Set Bornology

/-- A continuous exterior function has the same limit on the plane as on the nonreal points. -/
theorem tendsto_infty_of_nonreal {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {a : E} {U : Set ℂ} (hU : IsOpen U) (hUb : U ∈ cobounded ℂ)
    (hf : ContinuousOn f U)
    (hlim : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a)) :
    Tendsto f (cobounded ℂ) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := hlim.eventually (Metric.ball_mem_nhds a (half_pos hε))
  rw [Filter.eventually_inf_principal] at he
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  have hV : IsOpen (U ∩ {z : ℂ | R < ‖z‖}) := hU.inter (isOpen_lt continuous_const continuous_norm)
  have hb := norm_le_of_nonreal hV
    ((hf.sub continuousOn_const).mono inter_subset_left) (ε / 2) (fun z hz him => by
      have hh := hR (show R ≤ ‖z‖ from le_of_lt hz.2) him
      simpa only [Metric.mem_ball, dist_eq_norm, Pi.sub_apply] using hh.le)
  filter_upwards [hUb, (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R))] with z hz hzR
  have hh := hb z ⟨hz, hzR⟩
  exact (by simpa only [dist_eq_norm, Pi.sub_apply] using hh : dist (f z) a ≤ ε / 2).trans_lt (half_lt_self hε)

end CatalanCore.Uniform.Decay.Machine.RH.Solves


