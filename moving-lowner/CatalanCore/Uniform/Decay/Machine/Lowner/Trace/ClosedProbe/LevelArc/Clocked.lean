module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc.Endpoints
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLeg
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Tangent
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc
open Complex Set Filter Topology

/-- Row2's actual analytic leg, mass clock, selected lift and downward endpoint tangent. -/
structure ClockedData (p : Simple.Parameters) (v : Simple.Coordinates) (j : ℝ) where
  duration : ℝ
  positive : 0<duration
  geometry : Arc.ClockedLeg v.xi v.eta (Trace.potential v.xi v.eta p.charges)
    duration ((-(Primitive.w v.xi v.eta j)⁻¹:ℝ):ℂ)
  junction : geometry.leg.γ 1=(j:ℂ)

 theorem Data.exists_clockedData {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j)
    (hn : Simple.Shape p v) (hb : ∀ t : ℝ, 1≤t → p.N v.v t<0) (hj : j < -(p.g:ℝ))
    (hzero : Primitive.U v.xi v.eta p.charges j=0)
    (hheight : 0<j+Trace.firstMoment p.charges/2) : Nonempty (ClockedData p v j) := by
  obtain ⟨T,hT,hd⟩ := A.duration_finite
  let u := -(Primitive.w v.xi v.eta j)⁻¹
  let K := Trace.potentialExtension v.xi v.eta p.charges u
  obtain ⟨hKa,hKe,hKd,hKr,hKi,hKpos⟩ := Trace.ClosedProbe.positive_end_extension p v hn hb hj hzero hheight
  let F : Arc.FiniteEnd A.arc := {
    bound := T
    positive := hT
    duration := hd
    point := (u:ℂ)
    limit := by simpa only [hd,Arc.Duration.terminalFilter] using A.end_limit
    extension := K
    analytic := hKa
    noncritical := hKd
    agrees := hKe }
  have hu : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (neg_ne_zero.mpr (inv_ne_zero (Primitive.w_positive v.xi v.eta j hn.eta_pos).ne'))
  have hc := Trace.ClosedProbe.explicit_cover p v hn hb
  obtain ⟨C⟩ := F.exists_clockedLeg hn.eta_pos hc.2.1 hc.1 hc.2.2.1
    (fun z hz => hc.2.2.2 z hz.1 hz.2.2)
    (fun w hw => Trace.ClosedProbe.potential_odd p v hn hb hw) hu (by rfl)
    (Trace.ClosedProbe.junction_tangent_im_neg p v hn hb hj)
  change Arc.ClockedLeg v.xi v.eta (Trace.potential v.xi v.eta p.charges) T (u:ℂ) at C
  refine ⟨⟨T,hT,C,?_⟩⟩
  rw [C.finish]
  have he : (u:ℂ)=CoverAux.deck (Primitive.w v.xi v.eta j:ℂ) := by simp [u,CoverAux.deck]
  rw [he,CoverAux.projection_deck,Trace.projection_real_coordinate v.xi v.eta j hn.eta_pos]

 theorem ClockedData.lift_deriv_tip {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (C : ClockedData p v j) :
    deriv C.geometry.clocked.v 0 ≠ 0 := C.geometry.lift_deriv_tip

 theorem ClockedData.complex_level_tip {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (C : ClockedData p v j) :
    (fun ζ => Trace.potential v.xi v.eta p.charges (C.geometry.clocked.v ζ))
      =ᶠ[𝓝 (0:ℂ)] (fun ζ => I*(C.duration:ℂ)*ζ^3) := C.geometry.complex_level_tip

#print axioms ClockedData.lift_deriv_tip
#print axioms ClockedData.complex_level_tip
#print axioms Data.exists_clockedData
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc

