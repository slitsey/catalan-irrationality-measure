module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc.Endpoints
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.HeightPairData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Tangent
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc
open Complex Set Filter Topology

 theorem Data.exists_heightClockPair {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j)
    (hn : Simple.Shape p v) (hb : ∀ t : ℝ, 1≤t → p.N v.v t<0) (hj : j < -(p.g:ℝ))
    (hzero : Primitive.U v.xi v.eta p.charges j=0)
    (hheight : 0<j+Trace.firstMoment p.charges/2) :
    Nonempty (Trace.HeightClockPair v.xi v.eta p.charges j) := by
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
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Primitive.w_positive v.xi v.eta j hn.eta_pos).ne')
  have hend : CoverAux.deck F.point=(Primitive.w v.xi v.eta j:ℂ) := by
    simp [F,u,CoverAux.deck]
  have hspec := Trace.potentialExtension_spec v.xi v.eta p.charges u hn.eta_pos
    (Trace.regular_deck_coordinate v.xi v.eta p.charges hn.eta_pos (Trace.ClosedProbe.junction_off_charges p hj))
  have hext : F.extension F.point=Trace.potential v.xi v.eta p.charges F.point := hspec.2.1
  have hoddEnd : Trace.potential v.xi v.eta p.charges (CoverAux.deck F.point) =
      -Trace.potential v.xi v.eta p.charges F.point := by
    simpa only [F,CoverAux.deck,←Complex.ofReal_inv,←Complex.ofReal_neg] using
      Trace.ClosedProbe.potential_boundary_odd p v hn hb hu
  have hc := Trace.ClosedProbe.explicit_cover p v hn hb
  exact Trace.exists_height_clock_pair_data_of_finiteEnd F hn.eta_pos (Trace.ClosedProbe.moments p v hn hb)
    hc.1 hc.2.2.1 (fun z hz => hc.2.2.2 z hz.1 hz.2.2)
    (fun w hw => Trace.ClosedProbe.potential_odd p v hn hb hw) hend hext hoddEnd (by rfl)
    (Trace.ClosedProbe.junction_tangent_im_neg p v hn hb hj)




#print axioms Data.exists_heightClockPair
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc
