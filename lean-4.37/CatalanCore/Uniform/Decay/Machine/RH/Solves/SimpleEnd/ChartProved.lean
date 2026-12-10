module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ChartFromMatching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingDisc
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem simple_end_chart_proved {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ) (e : ℝ) (a b : Fin 4)
    (he : ∃ i : Fin 6, simplePoint C i = e ∧ simplePair i = (a,b)) :
    ∃ U : Set ℂ, (e : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  exact simple_end_chart_from_matching hP C D hD
    (fun _k _E B => EndDisc.lower_matching_disc hP B hD) e a b he

#print axioms simple_end_chart_proved
end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
