module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.WindowIdentity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Geometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def branch (ξ η J : ℝ) (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  inverseSheet ξ η z (cutRoot J (E z) z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))

namespace ShoreWindow
variable {L : AnalyticLeg} {t : ℝ} (S : ShoreWindow L t)

theorem branch_differentiableOn {ξ η J : ℝ} (hη : 0 < η) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E (L.γ '' S.V)) :
    DifferentiableOn ℂ (branch ξ η J E) (L.γ '' S.V) := by
  rintro z ⟨τ, hτ, rfl⟩
  have hz := S.above τ hτ
  have hs : L.γ τ - (J : ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa only [sub_im, ofReal_im, sub_zero] using ne_of_gt hz
  have hl : L.γ τ - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    have hh : 0 < (L.γ τ - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)).im := by simpa using add_pos hz hη
    exact ne_of_gt hh
  have he := hE.differentiableAt (S.image_open.mem_nhds ⟨τ, hτ, rfl⟩)
  have hj := (Complex.differentiableAt_sqrt hs).comp (L.γ τ) (differentiableAt_id.sub_const (J : ℂ))
  have hlow := (Complex.differentiableAt_sqrt hl).comp (L.γ τ) (differentiableAt_id.sub_const _)
  exact (((differentiableAt_id.sub_const (ξ : ℂ)).add
    ((hj.mul (he.neg.div_const (2 : ℂ)).cexp).mul hlow)).div_const (η : ℂ)).differentiableWithinAt

theorem branch_square {ξ η J : ℝ}
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {E : ℂ → ℂ} (hexp : ∀ τ ∈ S.V, Complex.exp (E (L.γ τ)) = (L.γ 1 - L.γ τ) / (L.γ 0 - L.γ τ))
    {τ : ℂ} (hτ : τ ∈ S.V) :
    (cutRoot J (E (L.γ τ)) (L.γ τ) * Complex.sqrt (L.γ τ - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))^2 =
      (L.γ τ - (ξ : ℂ))^2 + (η : ℂ)^2 := by
  apply discriminant_square
  rw [← ha]
  apply cutRoot_square (S.ends τ hτ).1.symm
  · rw [← hJ]
    exact (S.ends τ hτ).2.symm
  · simpa only [hJ] using hexp τ hτ

theorem branches_deck {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ)) :
    ∀ τ ∈ S.V, branch ξ η J S.Ep (L.γ τ) = deck (branch ξ η J S.Em (L.γ τ)) := by
  intro τ hτ
  exact sheet_exchange hη.ne' (S.jump τ hτ) (S.branch_square ha hJ S.exp_minus hτ)

theorem branches_upper {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ)) :
    ∀ τ ∈ S.V, 0 < (branch ξ η J S.Ep (L.γ τ)).im ∧ 0 < (branch ξ η J S.Em (L.γ τ)).im := by
  intro τ hτ
  exact ⟨inverseSheet_upper hη (S.above τ hτ) (S.branch_square ha hJ S.exp_plus hτ),
    inverseSheet_upper hη (S.above τ hτ) (S.branch_square ha hJ S.exp_minus hτ)⟩

theorem branches_projection {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ)) :
    ∀ τ ∈ S.V, projection ξ η (branch ξ η J S.Ep (L.γ τ)) = L.γ τ ∧
      projection ξ η (branch ξ η J S.Em (L.γ τ)) = L.γ τ := by
  intro τ hτ
  exact ⟨projection_inverseSheet hη.ne' (S.branch_square ha hJ S.exp_plus hτ),
    projection_inverseSheet hη.ne' (S.branch_square ha hJ S.exp_minus hτ)⟩

theorem plus_agrees (ξ η J : ℝ) {τ : ℂ} (hτ : τ ∈ S.V) (hi : 0 < τ.im) :
    sheet L ξ η J (L.γ τ) = branch ξ η J S.Ep (L.γ τ) := by
  unfold sheet radical q branch
  rw [S.plus τ hτ hi]

theorem minus_agrees (ξ η J : ℝ) {τ : ℂ} (hτ : τ ∈ S.V) (hi : τ.im < 0) :
    sheet L ξ η J (L.γ τ) = branch ξ η J S.Em (L.γ τ) := by
  unfold sheet radical q branch
  rw [S.minus τ hτ hi]

end ShoreWindow
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ShoreWindow.branches_deck
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ShoreWindow.branches_projection
