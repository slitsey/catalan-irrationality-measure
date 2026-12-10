module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Charges

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

def finiteClosedUpper : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0}

noncomputable def continuedPotential (W : ℂ → ℂ) : ℂ → ℂ := extendFrom upper W

theorem continuedPotential_eq {W : ℂ → ℂ} (hW : ContinuousOn W upper) {z : ℂ} (hz : z ∈ upper) :
    continuedPotential W z = W z := extendFrom_extends hW z hz

theorem continuedPotential_germ {W : ℂ → ℂ} (hW : ContinuousOn W upper) {z : ℂ} (hz : z ∈ upper) :
    continuedPotential W =ᶠ[𝓝 z] W := by
  filter_upwards [upper_open.mem_nhds hz] with w hw
  exact continuedPotential_eq hW hw

theorem continuedPotential_continuous (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    ContinuousOn (continuedPotential W) finiteClosedUpper := by
  apply continuousOn_extendFrom
  · intro z hz
    change z ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.1
  · intro z hz
    by_cases hp : 0 < z.im
    · exact ⟨W z,(hW.differentiableAt (upper_open.mem_nhds hp)).continuousAt.continuousWithinAt⟩
    · have hi : z.im = 0 := le_antisymm (le_of_not_gt hp) hz.1
      have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
      have hj : z.re ≠ 0 := by
        intro hr
        apply hz.2
        rw [← he,hr,Complex.ofReal_zero]
      simpa only [he] using all_finite_boundary_limits d h hu hΘ hW hexp hder z.re hj

theorem continuedPotential_hasDerivAt {W : ℂ → ℂ} {z : ℂ}
    (hW : DifferentiableOn ℂ W upper) (hz : z ∈ upper) :
    HasDerivAt (continuedPotential W) (deriv W z) z :=
  (hW.differentiableAt (upper_open.mem_nhds hz)).hasDerivAt.congr_of_eventuallyEq
    (continuedPotential_germ hW.continuousOn hz)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
