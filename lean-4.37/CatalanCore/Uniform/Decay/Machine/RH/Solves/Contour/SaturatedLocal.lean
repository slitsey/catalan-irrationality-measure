module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedGermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscLimit
@[expose] public section
set_option autoImplicit false
open Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem real_saturated_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (x : ℝ) (hx : x ∈ C.interval 2) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ U : Set ℂ, (x : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨X,B,hneg⟩ := saturated_disc_with_decay hP C D hD hx hxmark
  exact ⟨ball (x : ℂ) B.radius,mem_ball_self B.radius_pos,
    ⟨B.chart_of_jump_limit δ (fun K hK hKU ε hε => B.saturated_jump_limit hP hD hneg K hK hKU ε hε)⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
