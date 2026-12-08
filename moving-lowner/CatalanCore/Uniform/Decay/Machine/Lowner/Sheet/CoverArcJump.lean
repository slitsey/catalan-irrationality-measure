module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverSquareEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcJump
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem negative_anchor_of_square_end (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0<η)
    (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ s ∈ Ico (0:ℝ) 1,0<(L.γ (s:ℂ)).im)
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0=0) (hud : deriv u 0≠0)
    (he : (fun ζ => L.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => (J:ℂ)+(u ζ)^2))
    {W : ℂ → ℂ} {k : ℂ}
    (hW : Tendsto W (𝓝[upper] (rawRealSheet ξ η J)) (𝓝 k)) (hk : k.im<0) :
    ∃ t : OpenUnit, (W (plusTrace L ξ η J (fun s hs => hup s ⟨hs.1.le,hs.2⟩) t)).im<0 := by
  have htrace := plusTrace_raw_at_square_end L hη ha hJ hup hu hu0 hud he
  have hsa : (J:ℂ)-((ξ:ℂ)+(η:ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa using neg_ne_zero.mpr hη.ne'
  have hsb : (J:ℂ)-(starRingEnd ℂ) ((ξ:ℂ)+(η:ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa using hη.ne'
  have hraw : ContinuousAt (rawBranch ξ η) (L.γ 1) := by
    rw [hJ]
    exact (rawBranch_differentiableAt ξ η hsa hsb).continuousAt
  have hγ : ContinuousAt (fun s : ℝ => L.γ (s:ℂ)) (1:ℝ) :=
    (L.hasStrictDerivAt (show (1:ℝ) ∈ Icc 0 1 by norm_num)).hasDerivAt.comp_ofReal.continuousAt
  have hl : Tendsto (fun s : ℝ => rawBranch ξ η (L.γ (s:ℂ))) (𝓝[<] 1) (𝓝 (rawRealSheet ξ η J)) := by
    have hh := (hraw.comp (f := fun s : ℝ => L.γ (s:ℂ)) (x := 1) hγ).tendsto
    simpa only [Function.comp_def,Complex.ofReal_one,hJ,rawBranch_real ξ hη J] using hh.mono_left nhdsWithin_le_nhds
  have hupraw : ∀ᶠ s : ℝ in 𝓝[<] 1, rawBranch ξ η (L.γ (s:ℂ)) ∈ upper := by
    filter_upwards [htrace] with s hs
    obtain ⟨hs,he⟩ := hs
    have hh := plusTrace_upper L hη ha hJ (fun r hr => hup r ⟨hr.1.le,hr.2⟩) ⟨s,hs⟩
    rwa [he] at hh
  have hlu : Tendsto (fun s : ℝ => rawBranch ξ η (L.γ (s:ℂ))) (𝓝[<] 1)
      (𝓝[upper] (rawRealSheet ξ η J)) := tendsto_nhdsWithin_iff.mpr ⟨hl,hupraw⟩
  have hneg : ∀ᶠ s : ℝ in 𝓝[<] 1, (W (rawBranch ξ η (L.γ (s:ℂ)))).im<0 :=
    (Complex.continuous_im.continuousAt.tendsto.comp (hW.comp hlu)).eventually (Iio_mem_nhds hk)
  obtain ⟨s,⟨hs,he⟩,hneg⟩ := (htrace.and hneg).exists
  exact ⟨⟨s,hs⟩,by rw [he]; exact hneg⟩

 theorem clocked_physical_jump_square_end (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0<η)
    (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ s ∈ Ico (0:ℝ) 1,0<(L.γ (s:ℂ)).im)
    (hend : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=0 ∧ deriv u 0≠0 ∧
      (fun ζ => L.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => L.γ 1+(u ζ)^2))
    {Θ W : ℂ → ℂ} {k : ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘodd : ∀ w ∈ upper,Θ (deck w) = -Θ w)
    (hWc : ContinuousOn W upper) (hWodd : ∀ w ∈ upper,W (deck w) = -W w)
    (hW : ∀ w ∈ upper,HasDerivAt W (Θ w*deriv (projection ξ η) w) w)
    (hboundary : Tendsto W (𝓝[upper] (rawRealSheet ξ η J)) (𝓝 k)) (hk : k.im<0)
    (C : ClockedLift L ξ η W) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    GJump L (fun τ => C.p τ/(Real.pi:ℂ))
      (fun z => physicalTheta L ξ η J Θ z-(Real.pi:ℂ)*I) t := by
  obtain ⟨u,hu,hu0,hud,he⟩ := hend
  rw [hJ] at he
  exact clocked_physical_jump_of_negative_anchor L hη ha hJ hup hΘ hΘodd hWc hWodd hW
    (negative_anchor_of_square_end L hη ha hJ hup hu hu0 hud he hboundary hk) C ht
#print axioms negative_anchor_of_square_end
#print axioms clocked_physical_jump_square_end
end CatalanCore.Uniform.Decay.Machine.LownerSheet
