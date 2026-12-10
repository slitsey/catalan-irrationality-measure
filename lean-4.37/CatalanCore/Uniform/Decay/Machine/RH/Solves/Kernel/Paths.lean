module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape.Paths

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Set Topology CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

/-- In an open subset of the plane every joined pair has a Lipschitz joining path. -/
theorem lipJoined_of_joinedIn {U : Set ℂ} (hU : IsOpen U) {x y : ℂ}
    (h : JoinedIn U x y) : LipJoined U x y := by
  classical
  obtain ⟨γ, hγ⟩ := h
  let R := {z | LipJoined U x z}
  have hS : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hsub : range γ ⊆ R ∪ (U \ R) := by
    rintro z ⟨t, rfl⟩
    by_cases hr : γ t ∈ R
    · exact Or.inl hr
    · exact Or.inr ⟨hγ t, hr⟩
  have hsource : ((range γ) ∩ R).Nonempty := by
    refine ⟨x, ⟨0, γ.source⟩, LipJoined.refl ?_⟩
    simpa only [γ.source] using hγ 0
  have hall := hS.subset_left_of_subset_union (reachable_open hU x) (unreachable_open hU x)
    disjoint_sdiff_right hsub hsource
  exact hall ⟨1, γ.target⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
