module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc.Ends
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc
open Complex Set Filter Topology

 theorem Data.duration_finite {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j) :
    ∃ (T : ℝ) (hT : 0 < T), A.arc.duration = Arc.Duration.finite T hT := by
  cases hd : A.arc.duration with
  | finite T hT => exact ⟨T,hT,rfl⟩
  | infinite =>
    have hh := A.arc.height_eq
    rw [hd] at hh
    exact False.elim (A.height_finite hh.symm)

 theorem Data.end_limit {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j) :
    Tendsto (fun t => (A.arc.map t).val) A.arc.duration.terminalFilter
      (𝓝 ((-(Primitive.w v.xi v.eta j)⁻¹:ℝ):ℂ)) := by
  apply OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr
  have h := A.arc.end_limit
  rw [A.embed,A.points] at h
  simpa [CoverAux.sphereEmbed,CoverAux.spherePoints,Arc.locusToHalfPlane,Function.comp_def] using h

 theorem Data.endpoint_limits {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j) :
    ∃ (T : ℝ) (hT : 0 < T), A.arc.duration = Arc.Duration.finite T hT ∧
      Tendsto (fun t => (A.arc.map t).val) (𝓝[>] (0:ℝ)) (𝓝 I) ∧
      Tendsto (fun t => (A.arc.map t).val) (𝓝[<] T)
        (𝓝 ((-(Primitive.w v.xi v.eta j)⁻¹:ℝ):ℂ)) := by
  obtain ⟨T,hT,hd⟩ := A.duration_finite
  refine ⟨T,hT,hd,A.arc.tip,?_⟩
  simpa only [hd,Arc.Duration.terminalFilter] using A.end_limit

#print axioms Data.end_limit
#print axioms Data.endpoint_limits
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc

