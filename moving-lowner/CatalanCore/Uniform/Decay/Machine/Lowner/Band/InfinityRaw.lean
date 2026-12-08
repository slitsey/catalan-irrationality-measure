module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityClosed
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Raw
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Asymptotic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem rawLift_tendsto_zero (d : Data) (hη : 0 < d.η) :
    Tendsto (rawLift d) atBot (𝓝 0) := by
  have hm : Tendsto (fun x : ℝ => 2*d.ξ-x) atBot atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_le_atBot (2*d.ξ-b)] with x hx
    linarith
  have hh := (Primitive.w_inv_tendsto_zero d.ξ d.η hη).comp hm
  apply hh.congr'
  exact Eventually.of_forall (fun x => by
    change (Primitive.w d.ξ d.η (2*d.ξ-x))⁻¹ = Primitive.w d.ξ d.η x
    rw [Primitive.w_inv d.ξ d.η _ hη]
    have hR : Primitive.R d.ξ d.η (2*d.ξ-x) = Primitive.R d.ξ d.η x := by
      unfold Primitive.R
      congr 1
      ring
    rw [hR]
    unfold Primitive.w
    ring)

theorem rawTrace_limits_of_closed_germ (d : Data) (hη : 0 < d.η) {W B : ℂ → ℂ}
    (hB : AnalyticAt ℂ B 0)
    (hBe : ∀ᶠ u in 𝓝 (0 : ℂ), 0 ≤ u.im → u ≠ 0 →
      B u = continuedPotential W (deck u)-(Real.pi : ℂ)*I*d.z u)
    (hodd : ∀ j : ℝ, j ≠ 0 → boundaryTrace W (-j⁻¹) = -boundaryTrace W j) :
    Tendsto (rawTrace d W) atBot (𝓝 (-(B 0).re)) ∧
      Tendsto (rawTrace d W) atTop (𝓝 (B 0).re) := by
  have hright : Tendsto (fun x => (-(rawLift d x)⁻¹ : ℝ)) atTop (𝓝 0) := by
    simpa only [rawLift,neg_zero] using (Primitive.w_inv_tendsto_zero d.ξ d.η hη).neg
  have hrightC : Tendsto (fun x => ((-(rawLift d x)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hright
  have hleftC : Tendsto (fun x => (rawLift d x : ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (rawLift_tendsto_zero d hη)
  constructor
  · have hh := (Complex.continuous_re.continuousAt.tendsto.comp (hB.continuousAt.tendsto.comp hleftC)).neg
    apply hh.congr'
    filter_upwards [hleftC.eventually hBe] with x hx
    have hw := rawLift_pos d hη x
    have hv := hx (by simp) (Complex.ofReal_ne_zero.mpr hw.ne')
    have hz : d.z (rawLift d x : ℂ) = (x : ℂ) := by
      rw [Data.z_ofReal,rawLift_projection d hη]
    rw [hz] at hv
    have hd : deck (rawLift d x : ℂ) = ((-(rawLift d x)⁻¹ : ℝ) : ℂ) := by simp [deck]
    rw [hd] at hv
    change B (rawLift d x) = boundaryTrace W (-(rawLift d x)⁻¹)-(Real.pi : ℂ)*I*(x : ℂ) at hv
    rw [hodd _ hw.ne'] at hv
    change -(B (rawLift d x)).re = (boundaryTrace W (rawLift d x)).re
    have hre := congrArg Complex.re hv
    simp only [Complex.sub_re,Complex.neg_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,zero_sub] at hre
    linarith
  · have hh := Complex.continuous_re.continuousAt.tendsto.comp (hB.continuousAt.tendsto.comp hrightC)
    apply hh.congr'
    filter_upwards [hrightC.eventually hBe] with x hx
    have hw := rawLift_pos d hη x
    have hu0 : ((-(rawLift d x)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hw.ne'))
    have hv := hx (by simp) hu0
    have hd : deck ((-(rawLift d x)⁻¹ : ℝ) : ℂ) = (rawLift d x : ℂ) := by simp [deck]
    have hz : d.z ((-(rawLift d x)⁻¹ : ℝ) : ℂ) = (x : ℂ) := by
      have ht := Data.z_deck d (rawLift d x : ℂ)
      simpa only [deck,Complex.ofReal_neg,Complex.ofReal_inv,Data.z_ofReal,rawLift_projection d hη] using ht
    rw [hd,hz] at hv
    change B ((-(rawLift d x)⁻¹ : ℝ) : ℂ) = boundaryTrace W (rawLift d x)-(Real.pi : ℂ)*I*(x : ℂ) at hv
    change (B ((-(rawLift d x)⁻¹ : ℝ) : ℂ)).re = (boundaryTrace W (rawLift d x)).re
    have hre := congrArg Complex.re hv
    simpa using hre

theorem rawTrace_limits_of_N1 (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper) (hW0 : W I = 0)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hmark : phaseInfinityValue d = (Real.pi : ℂ)*I) :
    Tendsto (rawTrace d W) atBot (𝓝 (levelInfinityValue d).re) ∧
      Tendsto (rawTrace d W) atTop (𝓝 (-(levelInfinityValue d).re)) := by
  obtain ⟨f,B,hf,hf0,hfd,hB,hB0,hfe,hBe⟩ := infinity_closed_germs d h hN hD hr hΘ hΘ0 hexp hW hW0 hder hmark
  have ht : ∀ j : ℝ, j ≠ 0 → Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 (boundaryTrace W j)) :=
    fun j hj => tendsto_extendFrom (all_finite_boundary_limits d h hu hΘ hW hexp hder j hj)
  have hh := rawTrace_limits_of_closed_germ d h.η_pos hB hBe
    (fun j hj => boundary_odd_of_limits hodd ht hj)
  simpa only [hB0,Complex.neg_re,neg_neg] using hh

#print axioms rawTrace_limits_of_N1

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
