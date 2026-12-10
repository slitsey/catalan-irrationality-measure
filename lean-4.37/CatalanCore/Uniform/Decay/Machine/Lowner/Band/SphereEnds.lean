module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Regularity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityLevel

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

variable {d : Data}

theorem BandCertificate.band_sphere_ends (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hΘ0 : Θ I = 0) (hW0 : W I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    (hphase : phaseInfinityValue d = (Real.pi : ℂ)*I) (hH : HRootsReal d)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands)
    (hHL : CoverAux.eval d.H (iv.1 : ℂ) ≠ 0) (hHR : CoverAux.eval d.H (iv.2 : ℂ) ≠ 0)
    (hcL : d.roots.count iv.1 = 1) (hcR : d.roots.count iv.2 = 1)
    (hband : ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = 0)
    (hleft : ∀ x < iv.1, rawTrace d W x < 0)
    (hright : ∀ x > iv.2, 0 < rawTrace d W x)
    {q J : ℝ} (hq : q ∈ Ioo iv.1 iv.2)
    (hJ : (J-iv.1)*(J-iv.2) = 0)
    (hmark : (rawPhase d Θ q).im*(2*J-iv.1-iv.2) > 0) :
    ∃ j : ℝ, ∃ E : Arc.Ends W (OnePoint ℂ),
      d.realProjection j = J ∧ E.embed = sphereEmbed ∧ E.point = spherePoints j ∧
      E.height 0 = ((|(rawPhase d W J).im| : ℝ) : WithTop ℝ) ∧ E.height 1 = ⊤ ∧ E.height 2 = ⊤ := by
  have hder' : ∀ w ∈ upper, HasDerivAt W (Θ w*zPrime d.η w) w := by
    intro w hw
    rw [← hder w hw]
    exact (hW.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt
  have hInf := infinity_end_models_of_N1 d h hN hD hr hΘ hΘ0 hexp hW hder' hodd hphase
  have hreg := positive_locus_regular_of_HRootsReal d h hH hW0 hexp hder
  have heq := primitive_eq_potential d hΘ hW hW0 hder
  have he : W =ᶠ[𝓝 I] d.potential Θ := heq.eventuallyEq_of_mem (upper_open.mem_nhds I_mem_upper)
  have horder : analyticOrderAt W I = 3 :=
    (analyticOrderAt_congr he).trans (d.potential_order_I h hΘ hΘ0 hexp)
  exact c.band_sphere_ends_of_models h hu hΘ hW hexp hder hodd hiv hHL hHR hcL hcR
    hband hleft hright hq hJ hmark hInf hreg horder

#print axioms BandCertificate.band_sphere_ends

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
