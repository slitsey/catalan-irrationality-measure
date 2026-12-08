module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.WindowSheet
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Primitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- The existing cover-fiber theorem in complex coordinates. -/
theorem projection_fiber {ξ η : ℝ} (hη : η ≠ 0) {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im)
    (he : projection ξ η w = projection ξ η v) : w = v ∨ w = deck v := by
  have hh : CatalanCore.Uniform.Decay.Machine.Lowner.Arc.project ξ η ⟨w, hw⟩ =
      CatalanCore.Uniform.Decay.Machine.Lowner.Arc.project ξ η ⟨v, hv⟩ := by
    simpa only [CatalanCore.Uniform.Decay.Machine.Lowner.Arc.project, projection, ofReal_div, ofReal_ofNat] using he
  rcases (CatalanCore.Uniform.Decay.Machine.Lowner.Arc.project_eq_iff hη _ _).mp hh with h | h
  · exact Or.inl (congrArg UpperHalfPlane.coe h)
  · exact Or.inr (by simpa only [CatalanCore.Uniform.Decay.Machine.Lowner.Arc.coe_deck, deck] using congrArg UpperHalfPlane.coe h)

namespace ShoreWindow
variable {L : AnalyticLeg} {t : ℝ} (S : ShoreWindow L t)

/-- The odd cover phase gives the two analytic one-sided physical germs. -/
theorem physical_jump {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {Θ h : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hodd : ∀ w ∈ upper, Θ (deck w) = -Θ w)
    (hphase : ∀ τ ∈ S.V, Θ (branch ξ η J S.Ep (L.γ τ)) * deriv L.γ τ =
      -(Real.pi : ℂ) * I * h τ) :
    GJump L h (fun z => physicalTheta L ξ η J Θ z - (Real.pi : ℂ)*I) t := by
  let Gp : ℂ → ℂ := fun z => Θ (branch ξ η J S.Ep z) - (Real.pi : ℂ)*I
  let Gm : ℂ → ℂ := fun z => Θ (branch ξ η J S.Em z) - (Real.pi : ℂ)*I
  have hbp := S.branch_differentiableOn (ξ := ξ) (J := J) hη S.Ep_hol
  have hbm := S.branch_differentiableOn (ξ := ξ) (J := J) hη S.Em_hol
  have hGp : DifferentiableOn ℂ Gp (L.γ '' S.V) := by
    apply (hΘ.comp hbp _).sub_const
    rintro z ⟨τ, hτ, rfl⟩
    exact (S.branches_upper hη ha hJ τ hτ).1
  have hGm : DifferentiableOn ℂ Gm (L.γ '' S.V) := by
    apply (hΘ.comp hbm _).sub_const
    rintro z ⟨τ, hτ, rfl⟩
    exact (S.branches_upper hη ha hJ τ hτ).2
  refine ⟨S.V, S.isOpen, S.center, S.subset, S.regular, Gp, Gm, hGp, hGm, ?_, ?_, ?_⟩
  · intro τ hτ hi
    unfold physicalTheta Gp
    change Θ (sheet L ξ η J (L.γ τ)) - (Real.pi : ℂ)*I = Θ (branch ξ η J S.Ep (L.γ τ)) - (Real.pi : ℂ)*I
    rw [S.plus_agrees ξ η J hτ hi]
  · intro τ hτ hi
    unfold physicalTheta Gm
    change Θ (sheet L ξ η J (L.γ τ)) - (Real.pi : ℂ)*I = Θ (branch ξ η J S.Em (L.γ τ)) - (Real.pi : ℂ)*I
    rw [S.minus_agrees ξ η J hτ hi]
  · intro τ hτ
    have ho : Θ (branch ξ η J S.Ep (L.γ τ)) = -Θ (branch ξ η J S.Em (L.γ τ)) := by
      rw [S.branches_deck hη ha hJ τ hτ]
      exact hodd _ (S.branches_upper hη ha hJ τ hτ).2
    have hp := hphase τ hτ
    dsimp [Gp, Gm]
    field_simp [S.regular τ hτ]
    linear_combination 2 * hp - deriv L.γ τ * ho

/-- A lifted zero-real-part arc gives zero-real-part physical shore values,
regardless of which of the two sheets is selected. -/
theorem primitive_zero_on_shores {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    {τ v : ℂ} (hτ : τ ∈ S.V) (hv : 0 < v.im)
    (hp : projection ξ η v = L.γ τ) (hz : (W v).re = 0) :
    (W (branch ξ η J S.Ep (L.γ τ))).re = 0 ∧
      (W (branch ξ η J S.Em (L.γ τ))).re = 0 := by
  have hep := (S.branches_projection hη ha hJ τ hτ).1.trans hp.symm
  have hem := (S.branches_projection hη ha hJ τ hτ).2.trans hp.symm
  constructor
  · rcases projection_fiber hη.ne' (S.branches_upper hη ha hJ τ hτ).1 hv hep with h | h
    · simpa only [h] using hz
    · rw [h, hodd v hv, neg_re, hz, neg_zero]
  · rcases projection_fiber hη.ne' (S.branches_upper hη ha hJ τ hτ).2 hv hem with h | h
    · simpa only [h] using hz
    · rw [h, hodd v hv, neg_re, hz, neg_zero]

end ShoreWindow
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ShoreWindow.physical_jump
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ShoreWindow.primitive_zero_on_shores
