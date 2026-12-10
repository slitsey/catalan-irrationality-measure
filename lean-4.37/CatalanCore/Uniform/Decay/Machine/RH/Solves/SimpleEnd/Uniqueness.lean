module

public import Mathlib

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set

theorem eqOn_of_deriv_eq_at_boundary {S : Set ℂ} {f g : ℂ → ℂ} {e : ℂ}
    (hS : IsOpen S) (hc : IsPreconnected S) (he : e ∈ closure S)
    (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S)
    (hd : S.EqOn (deriv f) (deriv g))
    (hfe : ContinuousWithinAt f S e) (hge : ContinuousWithinAt g S e)
    (h0 : f e = g e) : S.EqOn f g := by
  obtain ⟨a, ha⟩ := hS.exists_eq_add_of_deriv_eq hc hf hg hd
  haveI : NeBot (𝓝[S] e) := mem_closure_iff_nhdsWithin_neBot.mp he
  have hlim : Tendsto (fun z => f z - g z) (𝓝[S] e) (𝓝 0) := by
    simpa only [h0, sub_self] using hfe.tendsto.sub hge.tendsto
  have heq : (fun z => f z - g z) =ᶠ[𝓝[S] e] fun _ => a := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [ha hz]
    ring
  have ha0 : a = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq)
  intro z hz
  simpa only [ha0, add_zero] using ha hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
