module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoverValues
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverAnalytic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem coverSecond_continued_continuous (d : Data) (h : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w) :
    ContinuousOn (Band.continuedPotential (Integrals.coverSecond d Θ)) Band.finiteClosedUpper := by
  apply continuousOn_extendFrom
  · intro z hz
    change z ∈ closure {w : ℂ | 0<w.im}
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.1
  · intro z hz
    by_cases hp : 0<z.im
    · exact ⟨_,(Integrals.coverSecond_hasDerivAt d hΘ hp).continuousAt.continuousWithinAt⟩
    have hi : z.im=0 := le_antisymm (le_of_not_gt hp) hz.1
    have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hi]
    have hj : z.re ≠ 0 := by intro hr; apply hz.2; rw [←he,hr,Complex.ofReal_zero]
    simpa only [he] using Integrals.coverSecond_boundary_limit d h hu hΘ hexp hj

noncomputable def coverArcData (d : Data) (h : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w) {endpoint : ℂ}
    (B : BandArc.HeightArc d.ξ d.η (d.potential Θ) endpoint) {J : ℝ}
    (hstart : B.gamma B.a=(J:ℂ)) :
    Banded.ArcData J ((Band.continuedPotential (Integrals.coverSecond d Θ) (B.lift B.a)).re) := by
  have hΨ : DifferentiableOn ℂ (Integrals.coverSecond d Θ) upper :=
    fun z hz => (Integrals.coverSecond_hasDerivAt d hΘ hz).differentiableAt.differentiableWithinAt
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun z hz => (d.potential_analyticAt hΘ hz).differentiableAt.differentiableWithinAt
  refine {
    a := B.a
    b := B.b
    ordered := B.le
    gamma := B.gamma
    dGamma := B.dGamma
    W := fun t => Band.continuedPotential (d.potential Θ) (B.lift t)
    V := fun t => Band.continuedPotential (Integrals.coverSecond d Θ) (B.lift t)
    measurable := B.gamma_measurable
    continuous := B.gamma_continuous
    W_continuous := B.W_continuous
    V_continuous := (coverSecond_continued_continuous d h hu hΘ hexp).comp B.continuous B.closed
    gamma_derivative := B.gamma_derivative
    W_derivative := ?_
    V_derivative := ?_
    nonnegative := B.nonnegative
    start := hstart
    start_W := ?_
    start_V := rfl
    tip_W := ?_
    tip_V := ?_ }
  · intro t ht
    apply (B.W_derivative t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact Band.continuedPotential_eq hW.continuousOn (B.upper r hr)
  · intro t ht
    have he : (fun r => Band.continuedPotential (Integrals.coverSecond d Θ) (B.lift r)) =ᶠ[𝓝 t]
        (fun r => Integrals.coverSecond d Θ (B.lift r)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact Band.continuedPotential_eq hΨ.continuousOn (B.upper r hr)
    have hd := (Integrals.coverSecond_hasDerivAt d hΘ (B.upper t ht)).scomp t (B.derivative t ht)
    convert hd.congr_of_eventuallyEq he using 1
    rw [Band.continuedPotential_eq hW.continuousOn (B.upper t ht)]
    simp only [BandArc.HeightArc.dGamma,Primitive.projectionDerivative,zPrime,Complex.ofReal_div,Complex.ofReal_ofNat,smul_eq_mul]
    ring
  · rw [B.height B.a ⟨le_rfl,B.le⟩]
    simp
  · rw [B.height B.b ⟨B.le,le_rfl⟩]
    simp
  · rw [B.tip,Band.continuedPotential_eq hΨ.continuousOn I_mem_upper,Integrals.coverSecond_tip]
noncomputable def coverArcData_raw (d : Data) (h : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w) {endpoint : ℂ}
    (B : BandArc.HeightArc d.ξ d.η (d.potential Θ) endpoint) {J : ℝ}
    (hraw : B.lift B.a=(Band.rawLift d J:ℂ)) :
    Banded.ArcData J ((Band.boundaryTrace (Integrals.coverSecond d Θ) (Band.rawLift d J)).re) := by
  have hs : B.gamma B.a=(J:ℂ) := by
    rw [BandArc.HeightArc.gamma,hraw]
    change d.z (Band.rawLift d J:ℂ)=(J:ℂ)
    rw [d.z_ofReal,Band.rawLift_projection d h.η_pos J]
  have A := coverArcData d h hu hΘ hexp B hs
  exact { A with start_V := by simpa only [hraw,Band.continuedPotential,Band.boundaryTrace] using A.start_V }
#print axioms coverArcData_raw
#print axioms coverSecond_continued_continuous
#print axioms coverArcData
end CatalanCore.Uniform.Decay.Machine.LownerSheet


