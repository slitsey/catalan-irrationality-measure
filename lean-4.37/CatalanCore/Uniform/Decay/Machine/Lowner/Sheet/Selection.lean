module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ShoreTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseJump
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem plusTrace_upper (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (t : OpenUnit) :
    0 < (plusTrace L ξ η J hup t).im :=
  ((shoreAt L hup t).branches_upper hη ha hJ _ (shoreAt L hup t).center).1

theorem plusTrace_projection (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (t : OpenUnit) :
    projection ξ η (plusTrace L ξ η J hup t) = L.γ (t.val : ℂ) :=
  ((shoreAt L hup t).branches_projection hη ha hJ _ (shoreAt L hup t).center).1

/-- The sheet choice is constant along the arc: the negative marked end selects
the deck of its positive-imaginary-level lift. -/
theorem select_deck_of_negative_anchor (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {W : ℂ → ℂ} (hW : ContinuousOn W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (v : OpenUnit → ℂ) (hv : ∀ t, 0 < (v t).im)
    (hp : ∀ t, projection ξ η (v t) = L.γ (t.val : ℂ))
    (hl : ∀ t, 0 < (W (v t)).im)
    (hanchor : ∃ t : OpenUnit, (W (plusTrace L ξ η J hup t)).im < 0) :
    ∀ t : OpenUnit, plusTrace L ξ η J hup t = deck (v t) := by
  let f : OpenUnit → ℝ := fun t => (W (plusTrace L ξ η J hup t)).im
  have hpc := plusTrace_continuous L ξ J hη hup
  have hf : Continuous f := Complex.continuous_im.comp
    (hW.comp_continuous hpc (fun t => plusTrace_upper L hη ha hJ hup t))
  have hcases (t : OpenUnit) : plusTrace L ξ η J hup t = v t ∨ plusTrace L ξ η J hup t = deck (v t) :=
    projection_fiber hη.ne' (plusTrace_upper L hη ha hJ hup t) (hv t)
      ((plusTrace_projection L hη ha hJ hup t).trans (hp t).symm)
  have hnz : ∀ t : OpenUnit, f t ≠ 0 := by
    intro t
    rcases hcases t with he | he
    · dsimp [f]
      rw [he]
      exact (hl t).ne'
    · dsimp [f]
      rw [he, hodd _ (hv t), neg_im]
      exact neg_ne_zero.mpr (hl t).ne'
  obtain ⟨t0, ht0⟩ := hanchor
  haveI : PreconnectedSpace OpenUnit := Subtype.preconnectedSpace isPreconnected_Ioo
  have hc : IsPreconnected (f '' (univ : Set OpenUnit)) := isPreconnected_univ.image f hf.continuousOn
  have hneg : ∀ t : OpenUnit, f t < 0 := by
    intro t
    by_contra hn
    have hp0 : 0 < f t := lt_of_le_of_ne (le_of_not_gt hn) (hnz t).symm
    have hz : (0 : ℝ) ∈ f '' (univ : Set OpenUnit) := hc.ordConnected.out
      (show f t0 ∈ f '' univ from ⟨t0, mem_univ _, rfl⟩)
      (show f t ∈ f '' univ from ⟨t, mem_univ _, rfl⟩) ⟨ht0.le, hp0.le⟩
    obtain ⟨s, hs, he⟩ := hz
    exact hnz s he
  intro t
  rcases hcases t with he | he
  · have hh := hneg t
    dsimp [f] at hh
    rw [he] at hh
    exact (not_lt_of_gt (hl t) hh).elim
  · exact he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.select_deck_of_negative_anchor
