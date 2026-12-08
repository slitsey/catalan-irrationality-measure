module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.EndGrowth

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open scoped ComplexConjugate

 theorem simpleSystem_endGrowth (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ))
    (hG : ContinuousOn (reflectedField (physicalTheta H.geometry.leg ξ η j (Trace.phase ξ η p.charges)))
      (simpleSystem p H hj).suppᶜ) (a : ℂ) :
    EndGrowth (simpleSystem p H hj)
      (reflectedField (physicalTheta H.geometry.leg ξ η j (Trace.phase ξ η p.charges))) a := by
  apply Trace.endGrowth_of_phase_branches (simpleSystem p H hj) hG ξ η p.charges H.eta_pos (c := Real.pi) Real.pi_pos.le ?_ a
  intro z hz hi
  have hzS : z ∉ (H.geometry.leg.range ∪ (reflectLeg H.geometry.leg).range) ∪
      (realChainSystem (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities).supp := by
    simpa only [simpleSystem_support] using hz
  have hn : ‖(Real.pi : ℂ)*I‖ = Real.pi := by simp [norm_mul,Real.pi_pos.le]
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hzcL : conj z ∉ H.geometry.leg.range := by
      intro hh
      apply hzS
      apply Or.inl; apply Or.inr
      rw [reflectLeg_range]
      exact ⟨conj z,hh,by simp⟩
    have hci : 0 < (conj z).im := by simpa using neg_pos.mpr hi
    refine ⟨sheet H.geometry.leg ξ η j (conj z),
      sheet_upper H.geometry.leg H.eta_pos H.geometry.tip H.junction hzcL hci,
      Or.inr (sheet_projection H.geometry.leg H.eta_pos.ne' H.geometry.tip H.junction hzcL),?_⟩
    rw [reflectedField_lower _ hi]
    change ‖conj (Trace.phase ξ η p.charges (sheet H.geometry.leg ξ η j (conj z)))+(Real.pi : ℂ)*I‖ ≤ _
    exact (norm_add_le _ _).trans (by simp only [norm_conj,hn]; linarith)
  · have hzL : z ∉ H.geometry.leg.range := fun hh => hzS (Or.inl (Or.inl hh))
    refine ⟨sheet H.geometry.leg ξ η j z,
      sheet_upper H.geometry.leg H.eta_pos H.geometry.tip H.junction hzL hi,
      Or.inl (sheet_projection H.geometry.leg H.eta_pos.ne' H.geometry.tip H.junction hzL),?_⟩
    rw [reflectedField_upper _ hi.le]
    change ‖Trace.phase ξ η p.charges (sheet H.geometry.leg ξ η j z)-(Real.pi : ℂ)*I‖ ≤ _
    exact (norm_sub_le _ _).trans (by rw [hn]; linarith)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleSystem_endGrowth
