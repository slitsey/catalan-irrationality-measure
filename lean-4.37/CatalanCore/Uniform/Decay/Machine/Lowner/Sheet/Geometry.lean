module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcLog
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Algebra

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def q (L : AnalyticLeg) (J : ℝ) (z : ℂ) : ℂ := cutRoot J (arcLog L z) z
noncomputable def radical (L : AnalyticLeg) (ξ η J : ℝ) (z : ℂ) : ℂ :=
  q L J z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I))
noncomputable def sheet (L : AnalyticLeg) (ξ η J : ℝ) (z : ℂ) : ℂ :=
  inverseSheet ξ η z (radical L ξ η J z)

theorem q_square (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ)) {z : ℂ} (hz : z ∉ L.range) :
    q L J z ^ 2 = z - L.γ 0 := by
  have ha : L.γ 0 ≠ z := fun h => hz ⟨0, by norm_num, by simpa using h⟩
  have hj : (J : ℂ) ≠ z := fun h => hz ⟨1, by norm_num, by simpa [hJ] using h⟩
  exact cutRoot_square ha hj (by simpa only [hJ] using exp_arcLog L hz)

theorem radical_square (L : AnalyticLeg) {ξ η J : ℝ}
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {z : ℂ} (hz : z ∉ L.range) :
    radical L ξ η J z ^ 2 = (z - (ξ : ℂ))^2 + (η : ℂ)^2 :=
  discriminant_square (by simpa only [ha] using q_square L hJ hz)

theorem sheet_projection (L : AnalyticLeg) {ξ η J : ℝ} (hη : η ≠ 0)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {z : ℂ} (hz : z ∉ L.range) : projection ξ η (sheet L ξ η J z) = z :=
  projection_inverseSheet hη (radical_square L ha hJ hz)

theorem sheet_upper (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {z : ℂ} (hz : z ∉ L.range) (hzi : 0 < z.im) : 0 < (sheet L ξ η J z).im :=
  inverseSheet_upper hη hzi (radical_square L ha hJ hz)

theorem q_differentiableAt (L : AnalyticLeg) (J : ℝ) {z : ℂ}
    (hz : z ∉ L.range) (hzi : 0 < z.im) : DifferentiableAt ℂ (q L J) z := by
  have hs : z - (J : ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa only [sub_im, ofReal_im, sub_zero] using ne_of_gt hzi
  have hd := (Complex.differentiableAt_sqrt hs).comp z ((differentiableAt_id).sub_const (J : ℂ))
  have he := (((arcLog_differentiableAt L hz).neg).div_const (2 : ℂ)).cexp
  exact hd.mul he

theorem radical_differentiableAt (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0 < η)
    {z : ℂ} (hz : z ∉ L.range) (hzi : 0 < z.im) :
    DifferentiableAt ℂ (radical L ξ η J) z := by
  have hs : z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    have hi : 0 < (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)).im := by
      simpa using add_pos hzi hη
    exact ne_of_gt hi
  exact (q_differentiableAt L J hz hzi).mul
    ((Complex.differentiableAt_sqrt hs).comp z (differentiableAt_id.sub_const _))

theorem sheet_differentiableAt (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0 < η)
    {z : ℂ} (hz : z ∉ L.range) (hzi : 0 < z.im) : DifferentiableAt ℂ (sheet L ξ η J) z := by
  exact ((differentiableAt_id.sub_const (ξ : ℂ)).add
    (radical_differentiableAt L ξ J hη hz hzi)).div_const (η : ℂ)

/-- The opposite logarithmic continuations give exactly the other cover sheet. -/
theorem sheet_exchange {ξ η J : ℝ} (hη : η ≠ 0) {z ep em : ℂ}
    (he : ep - em = 2 * (Real.pi : ℂ) * I)
    (hr : (cutRoot J em z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))^2 =
      (z - (ξ : ℂ))^2 + (η : ℂ)^2) :
    inverseSheet ξ η z (cutRoot J ep z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I))) =
      deck (inverseSheet ξ η z (cutRoot J em z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))) := by
  rw [cutRoot_opposite he, neg_mul]
  exact inverseSheet_deck hη hr

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.q_square
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_projection
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_upper
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_differentiableAt
