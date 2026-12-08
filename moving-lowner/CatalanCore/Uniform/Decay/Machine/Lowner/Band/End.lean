module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Injectivity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Charges
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.FiniteEnd

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem finite_end_height {W : ℂ → ℂ} {v : ℂ} (j : ℝ)
    (hv : Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v)) :
    Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W (j : ℂ))
      (𝓝 (v.im : WithTop ℝ)) := by
  have hval : Tendsto (Subtype.val : Upper → ℂ) (endFilter W (j : ℂ)) (𝓝 (j : ℂ)) := by
    unfold endFilter
    rw [comap_sphereEmbed_coe]
    exact tendsto_comap.mono_left inf_le_left
  have hvalU : Tendsto (Subtype.val : Upper → ℂ) (endFilter W (j : ℂ)) (𝓝[upper] (j : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hval,Filter.Eventually.of_forall fun q => q.property⟩
  exact WithTop.continuous_coe.continuousAt.tendsto.comp
    (Complex.continuous_im.continuousAt.tendsto.comp (hv.comp hvalU))

theorem finite_end_injectivity {W : ℂ → ℂ} {j r : ℝ} (hr : 0 < r)
    (hi : InjOn W (ball (j : ℂ) r ∩ upper)) :
    ∃ U ∈ 𝓝 ((j : ℂ) : OnePoint ℂ),
      InjOn (fun q : Arc.Locus W => W q.val)
        {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U} := by
  let B := ball (j : ℂ) r
  refine ⟨((↑) : ℂ → OnePoint ℂ) '' B,
    OnePoint.isOpenEmbedding_coe.image_mem_nhds.mpr (ball_mem_nhds _ hr),?_⟩
  intro q hq v hv he
  have hqb : q.val ∈ B := by
    change (q.val : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' B at hq
    obtain ⟨z,hz,hez⟩ := hq
    exact (OnePoint.coe_injective hez) ▸ hz
  have hvb : v.val ∈ B := by
    change (v.val : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' B at hv
    obtain ⟨z,hz,hez⟩ := hv
    exact (OnePoint.coe_injective hez) ▸ hz
  exact Subtype.ext (hi ⟨hqb,q.property.1⟩ ⟨hvb,v.property.1⟩ he)

/-- Height and local injectivity in exactly the form consumed by Arc.Ends,
including nonanalytic nonzero-phase radical endpoints. -/
theorem nonzero_phase_boundary_end (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hn : boundaryTrace Θ j ≠ 0) :
    Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W (j : ℂ))
      (𝓝 ((boundaryTrace W j).im : WithTop ℝ)) ∧
    ∃ U ∈ 𝓝 ((j : ℂ) : OnePoint ℂ),
      InjOn (fun q : Arc.Locus W => W q.val)
        {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U} := by
  obtain ⟨θ,v,hθ,heθ,hθexp,hv⟩ := uncharged_boundary_limits d h hΘ.continuousOn hW hexp hder hj hp h1 he
  have hθj : boundaryTrace Θ j = θ j := extendFrom_eq (real_mem_closure_upper j)
    ((hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ)
  obtain ⟨r,hr,hi⟩ := injective_upper_of_continuous_phase d.η j hW hj h.η_pos hθ heθ hder
    (by simpa only [hθj] using hn)
  exact ⟨finite_end_height j (tendsto_extendFrom ⟨v,hv⟩),finite_end_injectivity hr hi⟩

theorem not_sphere_cluster_of_upper_zero_exclusion {W : ℂ → ℂ} {z : ℂ}
    (he : ∀ᶠ w in 𝓝[upper] z, (W w).re ≠ 0) :
    ¬ MapClusterPt (z : OnePoint ℂ) (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed := by
  intro hc
  let F : Filter Upper := cocompact Upper ⊓ 𝓟 (positiveUpper W)
  have hcz : ClusterPt z (Filter.map (Subtype.val : Upper → ℂ) F) :=
    OnePoint.isOpenEmbedding_coe.isInducing.mapClusterPt_iff.mp hc
  let H : Filter ℂ := 𝓝 z ⊓ Filter.map (Subtype.val : Upper → ℂ) F
  haveI : NeBot H := hcz
  have hu : Filter.map (Subtype.val : Upper → ℂ) F ≤ 𝓟 upper := by
    apply le_principal_iff.mpr
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun q => q.property)
  have hH : H ≤ 𝓝[upper] z := le_inf inf_le_left (inf_le_right.trans hu)
  have hpF : ∀ᶠ q in F, q ∈ positiveUpper W :=
    (Filter.eventually_mem_principal (positiveUpper W)).filter_mono inf_le_right
  have hp : ∀ᶠ w in Filter.map (Subtype.val : Upper → ℂ) F, (W w).re = 0 := by
    apply Filter.mem_map.mpr
    filter_upwards [hpF] with q hq
    exact hq.1
  obtain ⟨w,hw,hp⟩ := ((he.filter_mono hH).and (hp.filter_mono inf_le_right)).exists
  exact hw hp

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
