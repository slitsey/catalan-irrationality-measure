module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.TipContact

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Machine.Lowner

theorem physical_freeArc (L : AnalyticLeg) {ξ η J T : ℝ} (hη : 0 < η) (hT : 0 < T)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (C : ClockedLift L ξ η W) (hv0 : C.v 0 = I) (hvd : deriv C.v 0 ≠ 0)
    (hclock : ∀ᶠ ζ in 𝓝 (0 : ℂ), W (C.v ζ) = ((T : ℂ)*I)*ζ^3) :
    FreeArcHypotheses (reflectedPotential L ξ η J W) J L.range := by
  have hu : ∀ z ∈ L.range, 0 ≤ z.im := by
    rintro z ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with hl | rfl
    · exact (hup t ⟨ht.1,hl⟩).le
    · simp only [ofReal_one,hJ,ofReal_im,le_refl]
  apply freeArc_of_touch L hJ hup (fun z hz => reflectedPotential_zero_arc L hu hz)
  exact ⟨L.γ 0,⟨0,by norm_num,by simp⟩,tip_positive_contact L hη hT ha hJ hW hodd C hv0 hvd hclock⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physical_freeArc
