module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Assemble

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy

/-- The probe rate needs no added sign hypothesis: a negative rate forces the
common blocks to be absent under the given real sign conditions. -/
theorem exists_solving_charge (D : ClassDRationalDesign) (σ : Measure ℂ)
    {b A : ℝ} (hball : BallMajA σ b A 1) (hmass : σ.real univ = (D.blocks.totalMass : ℝ))
    (L J dd ρ : ℝ) (hJ : J < 0)
    (hG : UpperEscapeHypotheses (idealGap D σ L))
    (hsym : ∀ z : ℂ, idealGap D σ L (star z) = idealGap D σ L z)
    {K : Set ℂ} (hK : FreeArcHypotheses (idealGap D σ L) J K)
    (hprobe : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ idealGap D σ L (t : ℂ))
    (hdd : helperDeficit D (fun t : ℝ => idealGap D σ L (t : ℂ)) J ≤ dd) :
    ∀ δ > 0, ∃ (x : ℝ) (C : Curve (ep D)),
      x < 0 ∧ C.σ = (fun _ => σ) ∧ C.ℓ = (fun _ => 2*L-δ) ∧ C.dd = (fun _ => dd) ∧
      C.pt = resolve D x ∧ AllowedContour D C.pt (C.Γ 0) ∧ C.Solves ρ 1 (countError D) ∧
      C.D = idealRate D σ L dd - (D.blocks.totalMass : ℝ)*δ := by
  by_cases hρ : 0 ≤ ρ
  · exact exists_solving_charge_nonneg D σ hball hmass L J dd ρ hJ hρ hG hsym hK hprobe hdd
  · have hn : D.blocks.common.n = 0 := by
      by_contra hne
      let j : Fin D.blocks.common.n := ⟨0, Nat.pos_of_ne_zero hne⟩
      have hp := hprobe j ((D.blocks.common.block j).u : ℝ) ⟨le_rfl, Rat.cast_le.mpr (D.blocks.common.block j).huv.le⟩
      have hb := hG.boundary ((D.blocks.common.block j).u : ℝ)
      linarith
    have hprobe0 : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
        ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -(0 : ℝ) ≤ idealGap D σ L (t : ℂ) := by
      intro j
      exact Fin.elim0 (hn ▸ j)
    have hi : ∀ (k : Fin (ep D).nSp) (s : Site), (ep D).probeInd k s = 0 := by
      intro k s
      simp [EP.probeInd, ep, hn]
    have hgas : (ep D).gasA ρ = (ep D).gasA 0 := by
      funext k s
      unfold EP.gasA
      split <;> simp [hi]
    intro δ hδ
    obtain ⟨x,C,hx,hσ,hℓ,hddC,hpt,hΓ,hS,hD⟩ :=
      exists_solving_charge_nonneg D σ hball hmass L J dd 0 hJ le_rfl hG hsym hK hprobe0 hdd δ hδ
    have hSρ : C.Solves ρ 1 (countError D) := by
      refine ⟨hS.equations, hS.inequality, hS.regular.integrable, hS.regular.continuous,
        hS.regular.ball, hS.regular.tails, hS.regular.sites, ?_, hS.regular.apart⟩
      simpa only [hgas] using hS.regular.deficit
    exact ⟨x,C,hx,hσ,hℓ,hddC,hpt,hΓ,hSρ,hD⟩

#print axioms exists_solving_charge

end CatalanCore.Uniform.Decay.Machine.Lowner
