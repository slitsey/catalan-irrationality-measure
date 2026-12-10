module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ResidueJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Gaps

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem rawLift_strictMono (d : Data) (hη : 0 < d.η) : StrictMono (rawLift d) := by
  apply strictMono_of_deriv_pos
  intro x
  change 0 < deriv (Primitive.w d.ξ d.η) x
  rw [(Primitive.w_hasDerivAt d.ξ d.η x hη).deriv]
  exact div_pos (Primitive.w_positive d.ξ d.η x hη) (Primitive.R_positive d.ξ d.η x hη)

theorem rawLift_tendsto_left (d : Data) (hη : 0 < d.η) (a : ℝ) :
    Tendsto (rawLift d) (𝓝[<] a) (𝓝[<] (rawLift d a)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(Primitive.w_continuous d.ξ d.η).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (rawLift_strictMono d hη) hx

theorem rawLift_tendsto_right (d : Data) (hη : 0 < d.η) (a : ℝ) :
    Tendsto (rawLift d) (𝓝[>] a) (𝓝[>] (rawLift d a)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(Primitive.w_continuous d.ξ d.η).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (rawLift_strictMono d hη) hx

theorem raw_logarithmic_phase_gap_jump (d : Data) (hη : 0 < d.η)
    {Θ K : ℂ → ℂ} {a α β : ℝ} {k : ℤ}
    (hK : AnalyticAt ℂ K (rawLift d a : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (rawLift d a : ℂ),
      2*Θ w = (k : ℂ)*Complex.log (w-rawLift d a)+K w)
    (hl : ∀ᶠ x : ℝ in 𝓝[<] a, (rawPhase d Θ x).im = α)
    (hr : ∀ᶠ x : ℝ in 𝓝[>] a, (rawPhase d Θ x).im = β) :
    α-β = (k : ℝ)*Real.pi/2 := by
  obtain ⟨hleft,hright⟩ := logarithmic_phase_one_sided_limits hK he
  have hleft' := hleft.comp (rawLift_tendsto_left d hη a)
  have hright' := hright.comp (rawLift_tendsto_right d hη a)
  have hα := tendsto_nhds_unique hleft'
    (tendsto_const_nhds.congr' (hl.mono fun _ h => h.symm))
  have hβ := tendsto_nhds_unique hright'
    (tendsto_const_nhds.congr' (hr.mono fun _ h => h.symm))
  linear_combination -hα+hβ

/-- The charge jump is determined by a meromorphic order, with no boundary
phase integral at the charge or on either adjacent gap. -/
theorem charged_raw_phase_gap_jump (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {a α β : ℝ} (ha : ∀ r ∈ d.roots, a ≠ r)
    (hl : ∀ᶠ x : ℝ in 𝓝[<] a, (rawPhase d Θ x).im = α)
    (hr : ∀ᶠ x : ℝ in 𝓝[>] a, (rawPhase d Θ x).im = β) :
    α-β = ((meromorphicOrderAt (squaredPhaseExtension d (rawLift d a))
      (rawLift d a : ℂ)).untop₀ : ℝ)*Real.pi/2 := by
  obtain ⟨_,K,hK,he⟩ := charged_phase_logarithmic_order d h hΘ hexp
    (ne_of_gt (rawLift_pos d h.η_pos a)) (by simpa only [rawLift_projection d h.η_pos a] using ha)
  exact raw_logarithmic_phase_gap_jump d h.η_pos hK he hl hr

/-- Once a connected gap reaches a tail, its phase is fixed by the tail limit. -/
theorem rawPhase_gap_value_of_limit (d : Data) (c : BandCertificate d) (h : d.Admissible)
    {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {G : Set ℝ} (hG : IsPreconnected G) (hu : G ⊆ baseUncharged d)
    (hout : ∀ x ∈ G, ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2)
    {l : Filter ℝ} [NeBot l] {γ : ℂ} (hlim : Tendsto (rawPhase d Θ) l (𝓝 γ))
    (hGl : ∀ᶠ x in l, x ∈ G) : ∀ x ∈ G, (rawPhase d Θ x).im = γ.im := by
  intro x hx
  have he : (fun y => (rawPhase d Θ y).im) =ᶠ[l] (fun _ => (rawPhase d Θ x).im) := by
    filter_upwards [hGl] with y hy
    exact rawPhase_constant_on_gap d c h hΘ hexp hG hu hout hx y hy
  have hli := Complex.continuous_im.continuousAt.tendsto.comp hlim
  exact (tendsto_nhds_unique (hli.congr' he) tendsto_const_nhds).symm

#print axioms charged_raw_phase_gap_jump
#print axioms rawPhase_gap_value_of_limit

theorem rawPhase_gap_closure_value (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {G : Set ℝ} (hu : G ⊆ baseUncharged d) {q α : ℝ}
    (hq : q ∈ closure G) (hqu : q ∈ baseUncharged d)
    (hv : ∀ x ∈ G, (rawPhase d Θ x).im = α) : (rawPhase d Θ q).im = α := by
  haveI : NeBot (𝓝[G] q) := mem_closure_iff_nhdsWithin_neBot.mp hq
  have hc := Complex.continuous_im.continuousAt.tendsto.comp
    (((rawPhase_continuousOn d h hΘ hexp) q hqu).mono hu).tendsto
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hv x hx).symm

#print axioms rawPhase_gap_closure_value

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
