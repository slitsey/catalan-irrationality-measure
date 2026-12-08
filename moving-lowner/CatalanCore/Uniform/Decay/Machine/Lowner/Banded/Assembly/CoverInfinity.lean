module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityClosed
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open LownerSheet CoverAux

/-- Actual Cover infinity limits from the coefficient bounds and marked phase.
Both phase and primitive use their continuous real-bank extensions. -/
theorem cover_infinity_limits (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀ w ∈ upper,Complex.exp (Θ w)=d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper) (hW0 : W I=0)
    (hder : ∀ w ∈ upper,deriv W w=Θ w*zPrime d.η w)
    (hmark : Band.phaseInfinityValue d=(Real.pi:ℂ)*I)
    (leg : AnalyticLeg) (J : ℝ) (ha : leg.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I)
    (hJ : leg.γ 1=(J:ℂ)) (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    {L : ℝ} (hL : L= -(Band.levelInfinityValue d).re) :
    Tendsto (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ)))
      (cocompact ℂ) (𝓝 0) ∧
    Tendsto (fun z => z*reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ)) z)
      (cocompact ℂ) (𝓝 0) ∧
    ∀ x : ℝ,Tendsto (fun y => reflectedPotential leg d.ξ d.η J (Band.continuedPotential W)
      (LownerField.vertical x y)-2*Real.pi*y) atTop (𝓝 (-2*L)) := by
  obtain ⟨f,B,hf,hf0,hfd,hB,hB0,hfe,hBe⟩ :=
    Band.infinity_closed_germs d h hN hD hr hΘ hΘ0 hexp hW hW0 hder hmark
  have hg := reflected_limits_of_germ leg d.ξ J h.η_pos ha hJ hup
    (Band.continuedPotential Θ) f hf hf0 hfd hfe
  refine ⟨hg.1,hg.2,?_⟩
  have he : ∀ᶠ ζ : ℂ in 𝓝 0,ζ ∈ upper → B ζ=Band.continuedPotential W (deck ζ)-
      (Real.pi:ℂ)*I*projection d.ξ d.η (deck ζ) := by
    filter_upwards [hBe] with ζ he hζ
    change B ζ=Band.continuedPotential W (deck ζ)-(Real.pi:ℂ)*I*d.z (deck ζ)
    rw [Data.z_deck]
    exact he hζ.le (upper_ne_zero hζ)
  intro x
  have hh := potential_limit_of_germ leg d.ξ J h.η_pos ha hJ
    (Band.continuedPotential W) B hB hB0 he x
  simpa only [Complex.neg_re,←hL] using hh
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.cover_infinity_limits
