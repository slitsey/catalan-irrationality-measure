module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.BasePhaseGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ClosedPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Raw

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem physical_germ_pullback (L : AnalyticLeg) {ξ η J x u : ℝ} {F θ B : ℂ → ℂ}
    (hB : AnalyticAt ℂ B (x : ℂ)) (hB0 : B (x : ℂ) = (u : ℂ))
    (hBs : B (x : ℂ) = sheet L ξ η J (x : ℂ))
    (hBt : Tendsto B (𝓝[upper] (x : ℂ)) (𝓝[upper] (u : ℂ)))
    (hsel : sheet L ξ η J =ᶠ[𝓝[upper] (x : ℂ)] B)
    (hθ : AnalyticAt ℂ θ (u : ℂ)) (hval : θ (u : ℂ) = F (u : ℂ))
    (he : θ =ᶠ[𝓝[upper] (u : ℂ)] F) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (x : ℂ) ∧
      E (x : ℂ) = physicalTheta L ξ η J F (x : ℂ) ∧
      E =ᶠ[𝓝[upper] (x : ℂ)] physicalTheta L ξ η J F := by
  let E : ℂ → ℂ := fun z => θ (B z)
  refine ⟨E,?_,?_,?_⟩
  · exact (show AnalyticAt ℂ θ (B (x : ℂ)) by rw [hB0]; exact hθ).comp hB
  · dsimp [E,physicalTheta]
    rw [←hBs,hB0,hval]
  · filter_upwards [hBt.eventually he,hsel] with z hz hs
    dsimp [E,physicalTheta]
    rw [hs]
    exact hz

/-- The closed-bank phase, rather than arbitrary real values of the chosen
upper logarithm, has an actual ordinary holomorphic boundary germ. -/
theorem cover_phase_real_germ (d : Data) (hd : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    {u x : ℝ} (hu : u ≠ 0) (hux : d.realProjection u=x)
    (hp : CoverAux.eval d.P (x : ℂ) ≠ 0) (h1 : x ≠ 1) (he : x ≠ d.e)
    (hr : ∀ r ∈ d.roots, x ≠ r) :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ (u : ℂ) ∧ θ (u : ℂ)=Band.continuedPotential Θ (u : ℂ) ∧
      θ =ᶠ[𝓝[upper] (u : ℂ)] Band.continuedPotential Θ := by
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun w hw => (d.potential_hasDerivAt hΘ hw).differentiableAt.differentiableWithinAt
  have hder : ∀ w ∈ upper, deriv (d.potential Θ) w=Θ w*zPrime d.η w :=
    fun w hw => (d.potential_hasDerivAt hΘ hw).deriv
  obtain ⟨θ,v,hθ,hv,heθ,hev⟩ := Band.regular_boundary_extension d hd hΘ hW hexp hder hu
    (by rw [hux]; exact hp) (by rw [hux]; exact h1) (by rw [hux]; exact he)
    (by rw [hux]; exact hr)
  refine ⟨θ,hθ,?_,?_⟩
  · symm
    change Band.boundaryTrace Θ u=θ (u : ℂ)
    exact (Band.boundaryTrace_eq_analytic_germ hθ heθ).eq_of_nhds
  · filter_upwards [heθ,self_mem_nhdsWithin] with w hw hi
    rw [Band.continuedPotential_eq hΘ.continuousOn hi]
    exact hw

theorem physicalCover_real_germ (L : AnalyticLeg) (d : Data) (hd : d.Admissible) {J x : ℝ}
    (ha : L.γ 0=(d.ξ : ℂ)+(d.η : ℂ)*I) (hJ : L.γ 1=(J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hxJ : x ≠ J)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    (hp : CoverAux.eval d.P (x : ℂ) ≠ 0) (h1 : x ≠ 1) (he : x ≠ d.e)
    (hr : ∀ r ∈ d.roots, x ≠ r) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (x : ℂ) ∧
      E (x : ℂ)=physicalTheta L d.ξ d.η J (Band.continuedPotential Θ) (x : ℂ) ∧
      E =ᶠ[𝓝[upper] (x : ℂ)] physicalTheta L d.ξ d.η J (Band.continuedPotential Θ) := by
  have hsel := sheet_real_germ L hd.η_pos ha hJ hup hxJ
  have hraw := rawBranch_analyticAt_real d.ξ hd.η_pos x
  have hwpos := Primitive.w_positive d.ξ d.η x hd.η_pos
  have hproj : d.realProjection (Primitive.w d.ξ d.η x)=x := Band.rawLift_projection d hd.η_pos x
  by_cases hright : J < x
  · rw [if_pos hright] at hsel
    obtain ⟨θ,hθ,hv,hg⟩ := cover_phase_real_germ d hd hΘ hexp hwpos.ne' hproj hp h1 he hr
    have hB0 : rawBranch d.ξ d.η (x : ℂ)=(Primitive.w d.ξ d.η x : ℂ) := by
      rw [rawBranch_real d.ξ hd.η_pos x,rawRealSheet_eq_coordinate]
    have hBt := rawBranch_tendsto_real (ξ := d.ξ) hd.η_pos x
    rw [rawRealSheet_eq_coordinate] at hBt
    exact physical_germ_pullback L hraw hB0
      (by rw [rawBranch_real d.ξ hd.η_pos x,sheet_real_right L hd.η_pos ha hJ hup hright]) hBt hsel hθ hv hg
  · rw [if_neg hright] at hsel
    have hleft : x < J := lt_of_le_of_ne (le_of_not_gt hright) hxJ
    let u : ℝ := -(Primitive.w d.ξ d.η x)⁻¹
    have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hwpos.ne')
    have huc : (u : ℂ)=deck (Primitive.w d.ξ d.η x : ℂ) := by simp [u,deck]
    have huproj : d.realProjection u=x := by
      apply Complex.ofReal_injective
      rw [←Data.z_ofReal]
      change projection d.ξ d.η (u : ℂ)=(x : ℂ)
      rw [huc,projection_deck]
      exact Trace.projection_real_coordinate d.ξ d.η x hd.η_pos
    obtain ⟨θ,hθ,hv,hg⟩ := cover_phase_real_germ d hd hΘ hexp hu huproj hp h1 he hr
    have hn : rawBranch d.ξ d.η (x : ℂ) ≠ 0 := by
      rw [rawBranch_real d.ξ hd.η_pos x,rawRealSheet_eq_coordinate]
      exact_mod_cast hwpos.ne'
    have hB : AnalyticAt ℂ (fun z => deck (rawBranch d.ξ d.η z)) (x : ℂ) := (hraw.inv hn).neg
    have hB0 : deck (rawBranch d.ξ d.η (x : ℂ))=(u : ℂ) := by
      rw [rawBranch_real d.ξ hd.η_pos x,rawRealSheet_eq_coordinate,←huc]
    have hBt := deck_rawBranch_tendsto_real (ξ := d.ξ) hd.η_pos x
    rw [rawRealSheet_eq_coordinate,←huc] at hBt
    exact physical_germ_pullback L hB hB0
      (by rw [rawBranch_real d.ξ hd.η_pos x,sheet_real_left L hd.η_pos ha hJ hup hleft]) hBt hsel hθ hv hg

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalCover_real_germ
