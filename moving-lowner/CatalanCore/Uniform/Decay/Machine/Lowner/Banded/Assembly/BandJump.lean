module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverArcJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Pair
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class
open LownerSheet CoverAux

/-- The square-end shore jump follows from the actual Numbers height check
and the pair's quadratic terminal coordinate. -/
theorem numbers_band_jump {D : ClassDRationalDesign} (n : Numbers D) {endpoint : ℂ}
    (P : BandArc.HeightClockPair n.data n.toNumbersAlgebra.potential endpoint)
    (hJ : P.geometry.leg.γ 1=(n.J:ℂ)) :
    ∀ t ∈ Ioo (0:ℝ) 1,GJump P.geometry.leg (fun τ => P.geometry.clocked.p τ/(Real.pi:ℂ))
      (fun z => physicalTheta P.geometry.leg n.data.ξ n.data.η n.J
        (Band.continuedPotential n.toNumbersAlgebra.phase) z-(Real.pi:ℂ)*I) t := by
  have hp := n.toNumbersAlgebra.phase_spec
  have hW := n.toNumbersAlgebra.potential_differentiable
  have hΘC := continuedPotential_hol hp.1
  have hΘodd := continuedPotential_odd hp.1 hp.2.2.2
  have hWodd := continuedPotential_odd hW (n.data.potential_odd hp.1 hp.2.2.2)
  have hdc : ∀ w ∈ upper,HasDerivAt (Band.continuedPotential n.toNumbersAlgebra.potential)
      (Band.continuedPotential n.toNumbersAlgebra.phase w*deriv (projection n.data.ξ n.data.η) w) w := by
    intro w hw
    rw [Band.continuedPotential_eq hp.1.continuousOn hw,(hasDerivAt_projection n.data.ξ n.data.η hw).deriv]
    have hh := Band.continuedPotential_hasDerivAt hW hw
    rw [n.toNumbersAlgebra.potential_derivative w hw] at hh
    exact hh
  have hclosed := Band.continuedPotential_continuous n.data n.admissible n.endpoints_uncharged
    hp.1 hW hp.2.1 n.toNumbersAlgebra.potential_derivative
  have hb : Tendsto (Band.continuedPotential n.toNumbersAlgebra.potential)
      (𝓝[upper] (rawRealSheet n.data.ξ n.data.η n.J))
      (𝓝 (Band.continuedPotential n.toNumbersAlgebra.potential (rawRealSheet n.data.ξ n.data.η n.J))) := by
    rw [rawRealSheet_eq_coordinate]
    exact continuedPotential_boundary hclosed (ne_of_gt (Primitive.w_positive _ _ _ n.admissible.η_pos))
  have hk : (Band.continuedPotential n.toNumbersAlgebra.potential
      (rawRealSheet n.data.ξ n.data.η n.J)).im<0 := by
    rw [rawRealSheet_eq_coordinate]
    exact n.raw_height
  intro t ht
  exact clocked_physical_jump_square_end P.geometry.leg n.admissible.η_pos P.geometry.tip hJ
    P.geometry.upper P.geometry.end_coordinate hΘC hΘodd (continuedPotential_hol hW).continuousOn
    hWodd hdc hb hk (P.geometry.clocked.continued hW) ht
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.numbers_band_jump
