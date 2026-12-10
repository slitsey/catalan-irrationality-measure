module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverTipContact
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverAnalytic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Pair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.TipIdentity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem cover_physical_freeArc (L : AnalyticLeg) {ξ η J T : ℝ} (hη : 0<η) (hT : 0<T)
    (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1, 0<(L.γ (t:ℂ)).im)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (C : ClockedLift L ξ η W) (hv0 : C.v 0=I) (hvd : deriv C.v 0 ≠ 0)
    {H : ℂ → ℂ} (hH : ContinuousAt H 0) (hH0 : 0<(H 0).re)
    (hclock : ∀ᶠ ζ in 𝓝 (0:ℂ), W (C.v ζ)=(T:ℂ)*I*ζ^3*H ζ) :
    FreeArcHypotheses (reflectedPotential L ξ η J W) J L.range := by
  have hu : ∀ z ∈ L.range, 0≤z.im := by
    rintro z ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with hl|rfl
    · exact (hup t ⟨ht.1,hl⟩).le
    · simp only [ofReal_one,hJ,ofReal_im,le_refl]
  apply freeArc_of_touch L hJ hup (fun z hz => reflectedPotential_zero_arc L hu hz)
  exact ⟨L.γ 0,⟨0,by norm_num,by simp⟩,
    cover_tip_positive_contact L hη hT ha hJ hW hodd C hv0 hvd hH hH0 hclock⟩

 theorem bandPair_freeArc (d : Data) (h : d.Admissible) {W : ℂ → ℂ} {endpoint : ℂ}
    (P : BandArc.HeightClockPair d W endpoint) {J : ℝ} (hJ : P.geometry.leg.γ 1=(J:ℂ))
    (hW : DifferentiableOn ℂ W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w) :
    FreeArcHypotheses (reflectedPotential P.geometry.leg d.ξ d.η J (Band.continuedPotential W)) J P.geometry.leg.range := by
  let C := P.geometry.clocked.continued hW
  have hv : AnalyticAt ℂ P.geometry.clocked.v 0 :=
    P.geometry.clocked.v_hol.analyticAt (P.geometry.leg.isOpen_W.mem_nhds (P.geometry.leg.Icc_subset 0 (by norm_num)))
  have hu : ∀ᶠ ζ in 𝓝 (0:ℂ), P.geometry.clocked.v ζ ∈ upper :=
    hv.continuousAt.preimage_mem_nhds (upper_open.mem_nhds (by rw [P.geometry.lift_tip]; exact I_mem_upper))
  have hc : ∀ᶠ ζ in 𝓝 (0:ℂ), Band.continuedPotential W (C.v ζ)=
      (P.duration:ℂ)*I*ζ^3*BandArc.tipFactor P.cubicEnd ζ := by
    have hh := P.geometry.complex_level_tip (hW.analyticAt (upper_open.mem_nhds I_mem_upper))
    filter_upwards [hu,hh] with ζ hζ he
    change Band.continuedPotential W (P.geometry.clocked.v ζ)=_
    rw [Band.continuedPotential_eq hW.continuousOn hζ,he]
  apply cover_physical_freeArc P.geometry.leg h.η_pos P.positive P.geometry.tip hJ P.geometry.upper
    (continuedPotential_hol hW) (continuedPotential_odd hW hodd) C
    P.geometry.lift_tip P.geometry.lift_deriv_tip (BandArc.tipFactor_analytic P.cubicEnd).continuousAt ?_ hc
  cases hb : P.cubicEnd <;> norm_num [BandArc.tipFactor]
#print axioms cover_physical_freeArc
#print axioms bandPair_freeArc
end CatalanCore.Uniform.Decay.Machine.LownerSheet
