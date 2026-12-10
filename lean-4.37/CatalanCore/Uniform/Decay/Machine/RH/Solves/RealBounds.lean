module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Set

/-- Continuity transfers a bound from both nonreal faces to their real boundary points. -/
theorem norm_le_of_nonreal {E : Type*} [NormedAddCommGroup E] {U : Set ℂ}
    (hU : IsOpen U) {f : ℂ → E} (hf : ContinuousOn f U) (B : ℝ)
    (hb : ∀ z ∈ U, z.im ≠ 0 → ‖f z‖ ≤ B) : ∀ z ∈ U, ‖f z‖ ≤ B := by
  intro z hz
  haveI : NeBot (𝓝[{w : ℂ | w.im ≠ 0}] z) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal z)
  have hc : ContinuousAt f z := (hf z hz).continuousAt (hU.mem_nhds hz)
  have ht : Tendsto (fun w => ‖f w‖) (𝓝[{w : ℂ | w.im ≠ 0}] z) (𝓝 ‖f z‖) :=
    hc.norm.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hnear : ∀ᶠ w in 𝓝[{w : ℂ | w.im ≠ 0}] z, w ∈ U :=
    nhdsWithin_le_nhds (hU.mem_nhds hz)
  filter_upwards [hnear, self_mem_nhdsWithin] with w hw him
  exact hb w hw him

/-- Analytic transition identities can be checked off the real line. -/
theorem eqOn_of_nonreal {E : Type*} [NormedAddCommGroup E] {U : Set ℂ}
    (hU : IsOpen U) {f g : ℂ → E} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, z.im ≠ 0 → f z = g z) : ∀ z ∈ U, f z = g z := by
  have hb := norm_le_of_nonreal hU (hf.sub hg) 0
    (fun z hz him => by change ‖f z - g z‖ ≤ 0; rw [he z hz him]; simp)
  intro z hz
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (le_antisymm (hb z hz) (norm_nonneg _))

#print axioms norm_le_of_nonreal
#print axioms eqOn_of_nonreal

end CatalanCore.Uniform.Decay.Machine.RH.Solves


