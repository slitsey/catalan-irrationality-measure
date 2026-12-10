module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimplePotential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.FreeArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialReal

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open scoped ComplexConjugate

noncomputable def simple_physical_of_infinity (p : Simple.Parameters) (D : ClassDRationalDesign) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (hd : Simple.DesignData p D)
    (hv : Simple.Shape p v) (hRight : ∀ t : ℝ, 1 ≤ t → p.N v.v t < 0)
    (hj : j < -(p.g : ℝ)) (hzero : Primitive.U v.xi v.eta p.charges j = 0)
    (hheight : 0 < j+Trace.firstMoment p.charges/2)
    (h0 : Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*simpleField p v H z) (cocompact ℂ) (𝓝 0))
    (hnorm : ∀ x : ℝ, Tendsto (fun y => reflectedPotential H.geometry.leg v.xi v.eta j
      (Trace.potential v.xi v.eta p.charges) (LownerField.vertical x y) - 2*Real.pi*y)
      atTop (𝓝 (-2*Primitive.L v.xi v.eta p.charges))) : Simple.PhysicalData p D v j := by
  let A := simple_analytic_data p v hv hRight hj hzero hheight
  let b := Classical.choose (simpleCharge_ball p H)
  let B := Classical.choose (Classical.choose_spec (simpleCharge_ball p H))
  have hball : BallMajA (simpleCharge p H) b B 1 :=
    Classical.choose_spec (Classical.choose_spec (simpleCharge_ball p H))
  have hidentity := simple_potential_identity p D v H hj hd A h0 hinf hnorm
  have he : idealGap D (simpleCharge p H) (Simple.level p v) =
      reflectedPotential H.geometry.leg v.xi v.eta j (Trace.potential v.xi v.eta p.charges) :=
    funext (fun z => (hidentity z).symm)
  have hu : ∀ z ∈ H.geometry.leg.range, 0 ≤ z.im :=
    fun z hz => leg_range_nonnegative H.geometry.leg H.junction H.geometry.upper hz
  have hzeros : ∀ z ∈ H.geometry.leg.range,
      reflectedPotential H.geometry.leg v.xi v.eta j (Trace.potential v.xi v.eta p.charges) z = 0 :=
    fun z hz => reflectedPotential_zero_arc H.geometry.leg hu hz
  have hsigns := Trace.ClosedProbe.real_signs p v hv hRight hj hzero
  have hmass := simple_charge_mass p D v H hj hd A h0 hinf
  refine ⟨simpleCharge p H,b,B,hball,hmass,simpleCharge_symmetric p H,H.geometry.leg.range,
    ?_,?_,?_,?_,H.arc,rfl,?_,?_,?_⟩
  · rw [he]
    exact physical_freeArc H.geometry.leg H.eta_pos H.positive H.geometry.tip H.junction H.geometry.upper
      A.W_hol A.W_odd H.geometry.clocked H.geometry.lift_tip H.geometry.lift_deriv_tip (by
        filter_upwards [H.geometry.complex_level_tip] with ζ hζ
        rw [hζ]
        ring)
  · intro z hz hi
    obtain ⟨t,ht,rfl⟩ := simpleCharge_upper_support p H z hz hi
    exact H.geometry.clocked.upperArc_range H.mass_clock.symm H.parameter_eq t ht
  · intro z hz
    rw [he]
    exact hzeros z hz
  · intro t
    rw [he]
    exact reflectedPotential_real_nonpos H.geometry.leg H.eta_pos H.geometry.tip H.junction H.geometry.upper
      p.charges (Trace.ClosedProbe.moments p v hv hRight).logarithmic hzero
      (fun x hx => (hsigns.2.1 x hx).le) (fun x hx => (hsigns.2.2.1 x hx).le) t
  · rw [he]
    have hupper := H.geometry.clocked.upperArc_ae_carrier H.arc.gamma_measurable H.mass_clock.symm H.parameter_eq
    have huc := simplePotential_continuous p v H A
    apply ae_add_measure_iff.mpr
    refine ⟨hupper.mono (fun z hz => hzeros z hz),?_⟩
    apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable (isClosed_eq huc continuous_const).measurableSet).mpr
    filter_upwards [hupper] with z hz
    rw [reflectedPotential_reflection]
    exact hzeros z hz
  · intro t ht
    rw [he]
    exact reflectedPotential_real_right H.geometry.leg H.eta_pos H.geometry.tip H.junction H.geometry.upper p.charges hzero ht
  · intro t ht
    exact Trace.ClosedProbe.probe_max p v hv hRight t

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simple_physical_of_infinity
