module

public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.FilledHull
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Topology Bornology
open TauCeti

/-- The filled hull of a closed bounded planar set is closed. -/
theorem isClosed_planar_filledHull {K : Set ℂ} (hK : IsClosed K) (hb : IsBounded K) :
    IsClosed (filledHull K) := by
  obtain ⟨p, hp⟩ := nonempty_compl_filledHull hb
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  rw [← isOpen_compl_iff, compl_filledHull_eq_connectedComponentIn hrank hb hp]
  exact hK.isOpen_compl.connectedComponentIn

/-- All boundary points of the filled region lie on the original compact set. -/
theorem frontier_planar_filledHull_sdiff_subset {K : Set ℂ} (hK : IsClosed K) (hb : IsBounded K) :
    frontier (filledHull K \ K) ⊆ K := by
  intro z hz
  by_contra hn
  have hzH : z ∈ filledHull K :=
    (closure_minimal sdiff_subset (isClosed_planar_filledHull hK hb)) hz.1
  have hzU : z ∈ filledHull K \ K := ⟨hzH, hn⟩
  apply hz.2
  rw [hK.isOpen_filledHull_sdiff.interior_eq]
  exact hzU

/-- Reflection preserves the filled hull of a reflection-invariant set. -/
theorem conj_mem_planar_filledHull_iff {K : Set ℂ}
    (hsym : ∀ z : ℂ, z ∈ K ↔ star z ∈ K) (z : ℂ) :
    star z ∈ filledHull K ↔ z ∈ filledHull K := by
  have himage : Complex.conjLIE.toHomeomorph '' Kᶜ = Kᶜ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact fun hh => hv ((hsym v).mpr hh)
    · intro hw
      refine ⟨star w, ?_, by simp⟩
      exact fun hh => hw ((hsym w).mpr (by simpa using hh))
  by_cases hz : z ∈ K
  · exact ⟨fun _ => subset_filledHull hz, fun _ => subset_filledHull ((hsym z).mp hz)⟩
  have he := Complex.conjLIE.toHomeomorph.image_connectedComponentIn (show z ∈ Kᶜ from hz)
  rw [himage] at he
  change (fun w : ℂ => star w) '' connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ (star z) at he
  change star z ∈ filledHull K ↔ z ∈ filledHull K
  simp only [mem_filledHull_iff]
  rw [← he]
  rw [isBounded_iff_forall_norm_le, isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun w hw => ?_⟩
    simpa using hR (star w) ⟨w, hw, rfl⟩
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa using hR w hw

end CatalanCore.Uniform.Decay.Machine.RH



