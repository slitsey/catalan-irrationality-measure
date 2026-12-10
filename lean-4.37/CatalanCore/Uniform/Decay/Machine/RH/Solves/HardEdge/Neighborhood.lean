module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Set Metric Bornology

/-- The hard-edge chart can be confined to the first left lens and separated from all other marked points and band openings. -/
theorem chart_neighborhood {P : CatalanMeasure.Parametric.Parameters} {C : Curve P} {δ : ℝ}
    {D : Lenses} (hD : D.Adapted C δ) :
    ∃ U : Set ℂ, IsOpen U ∧ (-1 : ℂ) ∈ U ∧ U ⊆ D.left ∧ IsBounded U ∧
      (∀ z ∈ U, z ∈ marked C → z = -1) ∧
      Disjoint U (closure D.rowRight ∪ closure D.column) := by
  have hleft : (-1 : ℂ) ∈ closure D.rowLeft := by
    simpa using (hD.rowLeft_trace (-1)).mpr ⟨C.order.1.le, le_rfl⟩
  have hfirst : (-1 : ℂ) ∈ D.left := hD.rowLeft_in_first hleft
  have hd01 : Disjoint (closure D.rowLeft) (closure D.rowRight) := by
    simpa using hD.bands_disjoint (show (0 : Fin 3) ≠ 1 by decide)
  have hd02 : Disjoint (closure D.rowLeft) (closure D.column) := by
    simpa using hD.bands_disjoint (show (0 : Fin 3) ≠ 2 by decide)
  have hright : (-1 : ℂ) ∉ closure D.rowRight := Set.disjoint_left.mp hd01 hleft
  have hcolumn : (-1 : ℂ) ∉ closure D.column := Set.disjoint_left.mp hd02 hleft
  let S : Set ℂ := marked C \ {(-1 : ℂ)}
  have hSfin : S.Finite := by
    have hf : (marked C).Finite := by simp [marked]
    exact hf.subset diff_subset
  let U := D.left ∩ Sᶜ ∩ (closure D.rowRight ∪ closure D.column)ᶜ ∩ ball (-1 : ℂ) 1
  have hU : IsOpen U :=
    ((hD.open_left.inter hSfin.isClosed.isOpen_compl).inter
      (isClosed_closure.union isClosed_closure).isOpen_compl).inter isOpen_ball
  have heU : (-1 : ℂ) ∈ U := by
    exact ⟨⟨⟨hfirst, by simp [S]⟩, not_or.mpr ⟨hright, hcolumn⟩⟩, mem_ball_self (by norm_num)⟩
  refine ⟨U, hU, heU, (fun z hz => hz.1.1.1), isBounded_ball.subset inter_subset_right, ?_, ?_⟩
  · intro z hz hm
    by_contra hzne
    exact hz.1.1.2 ⟨hm, hzne⟩
  · exact Set.disjoint_left.mpr fun z hz => hz.1.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

