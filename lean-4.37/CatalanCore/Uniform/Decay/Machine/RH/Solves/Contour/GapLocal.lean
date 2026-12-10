module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GapLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscLimit
@[expose] public section
set_option autoImplicit false
open Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem real_free_gap_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 3 ∨ I = 5)
    (x : ℝ) (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ U : Set ℂ, (x : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨X,B,hneg⟩ := gap_disc_with_decay hP C D hD hI hx hxmark
  exact ⟨ball (x : ℂ) B.radius,mem_ball_self B.radius_pos,
    ⟨B.chart_of_jump_limit δ (fun K hK hKU ε hε => B.free_gap_jump_limit hD hI hneg K hK hKU ε hε)⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
