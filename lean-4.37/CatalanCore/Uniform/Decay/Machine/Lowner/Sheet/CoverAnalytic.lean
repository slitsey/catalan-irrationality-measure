module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Closed
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Export
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem continuedPotential_hol {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) :
    DifferentiableOn ℂ (Band.continuedPotential W) upper := by
  intro z hz
  exact (Band.continuedPotential_hasDerivAt hW hz).differentiableAt.differentiableWithinAt
 theorem continuedPotential_zero {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (h0 : W I=0) :
    Band.continuedPotential W I=0 := by rw [Band.continuedPotential_eq hW.continuousOn I_mem_upper,h0]
 theorem continuedPotential_odd {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w) :
    ∀ w ∈ upper, Band.continuedPotential W (deck w) = -Band.continuedPotential W w := by
  intro w hw
  rw [Band.continuedPotential_eq hW.continuousOn (deck_mem_upper hw),
    Band.continuedPotential_eq hW.continuousOn hw,hodd w hw]
 theorem continuedPotential_boundary {W : ℂ → ℂ}
    (hc : ContinuousOn (Band.continuedPotential W) Band.finiteClosedUpper) {x : ℝ} (hx : x≠0) :
    ContinuousWithinAt (Band.continuedPotential W) upper (x:ℂ) := by
  have hm : (x:ℂ) ∈ Band.finiteClosedUpper := ⟨by simp,Complex.ofReal_ne_zero.mpr hx⟩
  exact (hc (x:ℂ) hm).mono (fun z hz => ⟨hz.le,upper_ne_zero hz⟩)

/-- Replacing the arbitrary exterior values of W by its continuous boundary
extension preserves every analytic clock field. -/
noncomputable def ClockedLift.continued {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) (hW : DifferentiableOn ℂ W upper) :
    ClockedLift L ξ η (Band.continuedPotential W) := {
  v := C.v
  v_hol := C.v_hol
  clock := C.clock
  p := C.p
  p_hol := C.p_hol
  p_real := C.p_real
  p_nonneg := C.p_nonneg
  p_pos := C.p_pos
  clock_deriv := C.clock_deriv
  clock_zero := C.clock_zero
  v_upper := C.v_upper
  project := C.project
  level := fun t ht => (Band.continuedPotential_eq hW.continuousOn (C.v_upper t ht)).trans (C.level t ht) }

 theorem coverPotential_derivative (d : Data) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) :
    ∀ w ∈ upper, HasDerivAt (Band.continuedPotential (d.potential Θ))
      (Θ w*deriv (projection d.ξ d.η) w) w := by
  intro w hw
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun z hz => (d.potential_analyticAt hΘ hz).differentiableAt.differentiableWithinAt
  have hh := Band.continuedPotential_hasDerivAt hW hw
  rw [(hasDerivAt_projection d.ξ d.η hw).deriv]
  simpa only [(d.potential_hasDerivAt hΘ hw).deriv] using hh
#print axioms continuedPotential_boundary
#print axioms coverPotential_derivative
end CatalanCore.Uniform.Decay.Machine.LownerSheet

