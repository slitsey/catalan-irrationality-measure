module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Chord
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightArc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set Complex Filter Topology CoverAux
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)
 theorem exists_height_clock_pair_using (d : Data) (h : d.Admissible) (b : Bool) (L : F.AnalyticLift b)
    (hW0 : W I=0) (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z) (hord : analyticOrderAt W I=3)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hclosed : ContinuousOn (Band.continuedPotential W) Band.finiteClosedUpper) {V : ℂ → ℂ}
    (hV : AnalyticAt ℂ V 0) (hV0 : V 0=(F.bound:ℂ)*I)
    (hVe : V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)))
    (hVord : analyticOrderAt (fun u => V u-V 0) 0=endOrder b) :
    ∃ C : ClockedLeg d.ξ d.η W F.bound (F.point:ℂ) b,
      ∃ B : HeightArc d.ξ d.η W (F.point:ℂ), B.a=0 ∧ B.b=F.bound ∧
      (∀ σ ∈ Icc (0:ℝ) 1, B.gamma (B.b-C.clocked.clock σ)=C.leg.γ (σ:ℂ)) ∧
      B.b-B.a=C.clocked.clock 1 ∧
      ∃ K : ℝ, 0≤K ∧ ∀ s ∈ Icc B.a B.b, ∀ t ∈ Icc B.a B.b,
        |s-t|≤K*‖B.gamma s-B.gamma t‖ := by
  obtain ⟨C,hCv⟩ := F.exists_clockedLeg_using d h b L hW0 hhol hord hreg hodd hV hV0 hVe hVord
  obtain ⟨B,ha,hb,hlift⟩ := F.heightArc_using L (ξ := d.ξ) h.η_pos hhol hreg hodd hclosed
  obtain ⟨K,hK,hchord⟩ := C.clock_chord_bound h.η_pos F.positive
  have hproject (t : ℝ) :
      B.gamma t=C.leg.γ (parameter b F.positive (F.bound-t):ℂ) := by
    change projection d.ξ d.η (B.lift t)=_
    rw [hlift,FiniteEnd.AnalyticLift.heightLift,projection_deck]
    have hh := C.clocked.project (parameter b F.positive (F.bound-t):ℂ)
      (C.leg.Icc_subset _ (parameter_mem b F.positive _))
    simpa only [hCv] using hh
  have hbound : ∀ s ∈ Icc B.a B.b, ∀ t ∈ Icc B.a B.b,
      |s-t|≤K*‖B.gamma s-B.gamma t‖ := by
    intro s hs t ht
    rw [ha,hb] at hs ht
    have h := hchord (parameter b F.positive (F.bound-s)) (parameter_mem b F.positive _)
      (parameter b F.positive (F.bound-t)) (parameter_mem b F.positive _)
    rw [clock_parameter b F.positive ⟨by linarith [hs.2],by linarith [hs.1]⟩,
      clock_parameter b F.positive ⟨by linarith [ht.2],by linarith [ht.1]⟩,
      show F.bound-s-(F.bound-t)=-(s-t) from by ring,abs_neg,←hproject s,←hproject t] at h
    exact h
  have hsync : ∀ σ ∈ Icc (0:ℝ) 1,
      B.gamma (B.b-C.clocked.clock σ)=C.leg.γ (σ:ℂ) := by
    intro σ hσ
    rw [hb,C.clock_eq,hproject,show F.bound-(F.bound-clock b F.bound σ)=clock b F.bound σ from by ring,
      parameter_clock b F.positive hσ]
  have hmass : B.b-B.a=C.clocked.clock 1 := by rw [ha,hb,C.clock_eq,clock_one,sub_zero]
  exact ⟨C,B,ha,hb,hsync,hmass,K,hK,hbound⟩
end FiniteEnd
#print axioms FiniteEnd.exists_height_clock_pair_using
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

