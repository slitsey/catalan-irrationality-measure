module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.FiniteEnd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Cover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Coordinates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.RegularEnds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc
open Complex Set Filter Topology

/-- The concrete finite positive level arc of row 2, with its spherical end. -/
structure Data (p : Simple.Parameters) (v : Simple.Coordinates) (j : ℝ) where
  ends : Arc.Ends (Trace.potential v.xi v.eta p.charges) (OnePoint ℂ)
  embed : ends.embed = CoverAux.sphereEmbed
  points : ends.point = CoverAux.spherePoints (-(Primitive.w v.xi v.eta j)⁻¹)
  height_pos : 0 < ends.height 0
  height_finite : ends.height 0 ≠ ⊤
  arc : Arc.LevelArc I ends 0

 theorem exists_data (p : Simple.Parameters) (v : Simple.Coordinates) (hn : Simple.Shape p v) (hb : ∀ t : ℝ, 1≤t → p.N v.v t<0)
    {j : ℝ} (hj : j < -(p.g:ℝ))
    (hzero : Primitive.U v.xi v.eta p.charges j = 0)
    (hheight : 0 < j+Trace.firstMoment p.charges/2) : Nonempty (Data p v j) := by
  obtain ⟨ha,heq,hd,hre,him,hpos⟩ := Trace.ClosedProbe.positive_end_extension p v hn hb hj hzero hheight
  have hsign := Trace.ClosedProbe.real_signs p v hn hb hj hzero
  have hU : ∀ t, Primitive.U v.xi v.eta p.charges t = 0 → t=j := by
    intro t ht
    rcases lt_trichotomy t j with h|h|h
    · exact False.elim ((ne_of_lt (hsign.2.1 t h)) ht)
    · exact h
    · exact False.elim ((ne_of_gt (hsign.2.2.1 t h)) ht)
  have hanchor : (Trace.potential v.xi v.eta p.charges (Primitive.w v.xi v.eta j:ℂ)).im < 0 := by
    rw [Trace.potential_left_im v.xi v.eta p.charges j hn.eta_pos (Trace.ClosedProbe.charges_weight p)
      (Trace.ClosedProbe.junction_left_charges p hj)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hheight
  obtain ⟨E,hemb,hpoints,hEpos,hEfinite,hE1,hE2⟩ :=
    CoverAux.exists_sphere_ends_regular_crossing v.xi v.eta j p.charges hn.eta_pos
      (W := Trace.potential v.xi v.eta p.charges)
      (K := Trace.potentialExtension v.xi v.eta p.charges (-(Primitive.w v.xi v.eta j)⁻¹))
      (boundary := fun r => Trace.potential v.xi v.eta p.charges (r:ℂ))
      (U := Primitive.U v.xi v.eta p.charges)
      (fun _ _ => rfl) (fun w hw => Trace.ClosedProbe.potential_odd p v hn hb hw) ha hd heq
      (fun r hr => (Trace.potential_continuousWithinAt v.xi v.eta p.charges r hn.eta_pos hr).tendsto)
      (fun r hr => Trace.potential_real_trace v.xi v.eta p.charges hn.eta_pos
        (Trace.ClosedProbe.logarithmic_balance p v hn hb) hr) hU hanchor
  have hc := Trace.ClosedProbe.explicit_cover p v hn hb
  obtain ⟨A⟩ := Arc.exists_levelArc E (c := I) (by norm_num) hc.1 hc.2.2.1
    (fun z hz => hc.2.2.2 z hz.1 hz.2.2) 0
  exact ⟨⟨E,hemb,hpoints,hEpos,hEfinite,A⟩⟩

 theorem Data.interior_noncritical {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j)
    (hn : Simple.Shape p v) (hb : ∀ t : ℝ, 1≤t → p.N v.v t<0) (t : ℝ) :
    deriv (Trace.potential v.xi v.eta p.charges) (A.arc.map t).val ≠ 0 := by
  have hp := (A.arc.map t).property
  exact (Trace.ClosedProbe.explicit_cover p v hn hb).2.2.2 _ hp.1 hp.2.2

 theorem Data.project_simple {p : Simple.Parameters} {v : Simple.Coordinates} {j : ℝ} (A : Data p v j)
    (hn : Simple.Shape p v) (hb : ∀ t : ℝ, 1≤t → p.N v.v t<0) :
    InjOn (fun t => Arc.project v.xi v.eta ⟨(A.arc.map t).val,(A.arc.map t).property.1⟩)
      A.arc.duration.interval := by
  apply A.arc.project_injOn hn.eta_pos.ne'
  intro w
  simpa only [Arc.coe_deck,CoverAux.deck] using
    Trace.ClosedProbe.potential_odd p v hn hb (show (w:ℂ) ∈ CoverAux.upper from w.im_pos)

#print axioms exists_data
#print axioms Data.project_simple
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc


