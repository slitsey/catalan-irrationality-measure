module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.End
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
 theorem finiteEnd_of_sphere {W : ℂ → ℂ} {E : Arc.Ends W (OnePoint ℂ)}
    (A : Arc.LevelArc I E 0) {j : ℝ} (hEe : E.embed=sphereEmbed) (hEp : E.point=spherePoints j)
    (hheight : E.height 0 ≠ ⊤) : ∃ F : FiniteEnd A,F.point=j := by
  have hj : j ≠ 0 := by
    intro hz
    have he : E.point 0=E.point 2 := by rw [hEp,hz]; rfl
    have hh := E.point_injective he
    norm_num at hh
  have hfinite : ∃ (T : ℝ) (hT : 0<T), A.duration=Arc.Duration.finite T hT := by
    cases hd : A.duration with
    | finite T hT => exact ⟨T,hT,rfl⟩
    | infinite =>
      have hh := A.height_eq
      rw [hd] at hh
      exact False.elim (hheight hh.symm)
  obtain ⟨T,hT,hd⟩ := hfinite
  have hlim : Tendsto (fun t => (A.map t).val) (𝓝[<] T) (𝓝 (j:ℂ)) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr
    have hh := A.end_limit
    rw [hEe,hEp,hd] at hh
    simpa [sphereEmbed,spherePoints,Arc.locusToHalfPlane,Arc.Duration.terminalFilter,Function.comp_def] using hh
  exact ⟨⟨T,hT,hd,j,hj,hlim⟩,rfl⟩
#print axioms finiteEnd_of_sphere
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
