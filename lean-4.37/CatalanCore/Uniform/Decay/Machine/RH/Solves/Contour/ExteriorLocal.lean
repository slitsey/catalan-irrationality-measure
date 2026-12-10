module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorLensLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ChangeLenses
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem real_exterior_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8)
    (x : ℝ) (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ U : Set ℂ, (x : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨X,B,hrow,hcontrol⟩ := exterior_disc_with_control hP C hδ D hD hI hx hxmark
  let A : Local P C δ (exteriorLenses D I) (ball (x : ℂ) B.radius) :=
    B.chart_of_jump_limit δ (fun K hK hKU ε hε => B.exterior_jump_limit δ D hI hrow K hK hKU ε hε)
  refine ⟨ball (x : ℂ) B.radius,mem_ball_self B.radius_pos,⟨?_⟩⟩
  exact local_change_lenses A D (ball_not_cobounded x B.radius)
    (fun z hz => X.ordinary (B.subset_primitives hz))
    (fun K hK hKU ε hε => B.exterior_lensRatio_limit hP hδ D hI hcontrol K hK hKU ε hε)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
