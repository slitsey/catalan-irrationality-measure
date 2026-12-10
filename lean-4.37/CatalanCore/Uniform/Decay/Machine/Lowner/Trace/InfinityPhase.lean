module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Filter Topology
noncomputable def phaseInfinity (ξ η : ℝ) (charges : List (ℝ × ℝ)) (ζ : ℂ) : ℂ :=
  (Real.pi:ℂ)*I+(charges.map fun q => (q.2:ℂ)*Complex.log (CoverAux.ratioInfinity ξ η q.1 ζ)).sum

 theorem phaseInfinity_analyticAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    AnalyticAt ℂ (phaseInfinity ξ η charges) 0 := by
  have hs : AnalyticAt ℂ (fun ζ => (charges.map fun q =>
      (q.2:ℂ)*Complex.log (CoverAux.ratioInfinity ξ η q.1 ζ)).sum) 0 := by
    induction charges with
    | nil => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) 0)
    | cons q qs ih =>
      simpa only [List.map_cons,List.sum_cons] using
        ((analyticAt_const.fun_mul (CoverAux.log_ratioInfinity_analyticAt ξ η q.1)).fun_add ih)
  exact analyticAt_const.fun_add hs

 theorem phaseInfinity_zero (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    phaseInfinity ξ η charges 0 = (Real.pi:ℂ)*I := by simp [phaseInfinity]

 theorem phaseInfinity_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {ζ : ℂ} (hζ : ζ ∈ CoverAux.upper) :
    phaseInfinity ξ η charges ζ = phase ξ η charges (CoverAux.deck ζ) := by
  unfold phaseInfinity phase
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [CoverAux.ratioInfinity_eq ξ η q.1 hη hζ]

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
