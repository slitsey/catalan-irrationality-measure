module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Geometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def physicalTheta (L : AnalyticLeg) (ξ η J : ℝ) (Θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Θ (sheet L ξ η J z)
noncomputable def physicalPrimitive (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  -2 * W (sheet L ξ η J z)

theorem physicalTheta_differentiableAt (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    {z : ℂ} (hz : z ∉ L.range) (hzi : 0 < z.im) :
    DifferentiableAt ℂ (physicalTheta L ξ η J Θ) z :=
  (hΘ.differentiableAt (upper_open.mem_nhds (sheet_upper L hη ha hJ hz hzi))).comp z
    (sheet_differentiableAt L ξ J hη hz hzi)

/-- The inverse-cover identity cancels the projection derivative in W'. -/
theorem physicalPrimitive_hasDerivAt (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {Θ W : ℂ → ℂ}
    (hW : ∀ w ∈ upper, HasDerivAt W (Θ w * deriv (projection ξ η) w) w)
    {z : ℂ} (hz : z ∉ L.range) (hzi : 0 < z.im) :
    HasDerivAt (physicalPrimitive L ξ η J W) (-2 * physicalTheta L ξ η J Θ z) z := by
  have hw := sheet_upper L hη ha hJ hz hzi
  have hds := (sheet_differentiableAt L ξ J hη hz hzi).hasDerivAt
  have hdp := (differentiableAt_projection ξ η hw).hasDerivAt
  have hchain := hdp.comp z hds
  have hid : HasDerivAt (fun v => projection ξ η (sheet L ξ η J v)) 1 z := by
    apply (hasDerivAt_id z).congr_of_eventuallyEq
    filter_upwards [L.isCompact_range.isClosed.isOpen_compl.mem_nhds hz] with v hv
    exact sheet_projection L hη.ne' ha hJ hv
  have he : deriv (projection ξ η) (sheet L ξ η J z) * deriv (sheet L ξ η J) z = 1 :=
    hchain.unique hid
  have hd := ((hW _ hw).comp z hds).const_mul (-2 : ℂ)
  convert hd using 1
  · funext y
    rfl
  · change -2 * physicalTheta L ξ η J Θ z =
    -2 * (Θ (sheet L ξ η J z) * deriv (projection ξ η) (sheet L ξ η J z) * deriv (sheet L ξ η J) z)
    rw [mul_assoc _ (deriv (projection ξ η) _) _, he, mul_one]
    rfl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalTheta_differentiableAt
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalPrimitive_hasDerivAt
