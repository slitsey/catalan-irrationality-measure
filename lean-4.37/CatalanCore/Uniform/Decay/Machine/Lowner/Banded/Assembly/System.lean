module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Representation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Support
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.EndGrowth
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverPrimitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhysicalSystemReal
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes CatalanCore.Decay.ComplexEnergy
open LownerSheet CoverAux

noncomputable def clockedSystem {κ : Type} [Fintype κ] {leg : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (clock : ClockedLift leg ξ η W) {J : ℝ} (hJ : leg.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (R : LegSystem κ) (hR : ∀ z ∈ R.supp,z.im=0) (hvertex : (J:ℂ) ∈ R.Sg) :=
  physicalSystemWithReal leg hJ hup (fun τ => clock.p τ/(Real.pi:ℂ))
    (clock.p_hol.div_const _) R hR hvertex

/-- Assemble the actual arc-plus-real system from its local analytic seams.
The only field assumptions concern the real-axis continuation and the two
local jumps; its end growth, transform, compact charge bound and carriers are
proved here. -/
noncomputable def clocked_system_analytic_data
    (D : ClassDRationalDesign) (d : Data) (h : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper,Complex.exp (Θ w)=d.phaseExp w)
    (leg : AnalyticLeg) (J : ℝ) (ha : leg.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I)
    (hJ : leg.γ 1=(J:ℂ)) (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (clock : ClockedLift leg d.ξ d.η W)
    {endpoint : ℂ} (B : BandArc.HeightArc d.ξ d.η W endpoint)
    (hc : clock.clock 1=B.b-B.a)
    (hsync : ∀ t ∈ Icc (0:ℝ) 1,B.gamma (B.b-clock.clock t)=leg.γ (t:ℂ))
    {K : ℝ} (hchord : ∀ s ∈ Icc B.a B.b,∀ t ∈ Icc B.a B.b,|s-t|≤K*‖B.gamma s-B.gamma t‖)
    (ν : Measure ℂ) {bν Aν : ℝ} (hνball : BallMajA ν bν Aν 1)
    {κ : Type} [Fintype κ] (R : LegSystem κ) (hR : ∀ z ∈ R.supp,z.im=0)
    (hvertex : (J:ℂ) ∈ R.Sg)
    (hνR : ∀ᵐ z ∂ν,z ∈ R.supp) (hnR : ∀ᵐ z ∂D.nodeMeasure,z ∈ R.supp)
    (hrealT : ∀ z ∉ R.supp,R.T z=cauchyTransform ν z-cauchyTransform D.nodeMeasure z)
    (hArc : ∀ t ∈ Ioo (0:ℝ) 1,GJump leg (fun τ => clock.p τ/(Real.pi:ℂ))
      (fun z => physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ) z-(Real.pi:ℂ)*I) t)
    (hReal : ∀ i t,t ∈ Ioo (0:ℝ) 1 → GJump (R.L i) (R.h i)
      (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ))) t)
    (hAxis : ∀ x : ℝ,(x:ℂ) ∉ R.supp → DifferentiableAt ℂ
      (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ))) (x:ℂ)) :
    AnalyticData D (clockedSystem clock hJ hup R hR hvertex) (Energy.arcPair B.gamma B.a B.b+ν)
      (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ))) := by
  let S := clockedSystem clock hJ hup R hR hvertex
  have hs : S.supp=(leg.range ∪ (reflectLeg leg).range) ∪ R.supp :=
    physicalSystemWithReal_support leg hJ hup _ _ R hR hvertex
  have hleg : leg.range ⊆ S.supp := fun z hz => by rw [hs]; exact Or.inl (Or.inl hz)
  have href : (reflectLeg leg).range ⊆ S.supp := fun z hz => by rw [hs]; exact Or.inl (Or.inr hz)
  have hupper := clock.upperArc_ae_carrier B.gamma_measurable hc hsync
  have harc : ∀ᵐ z ∂Energy.arcPair B.gamma B.a B.b,z ∈ S.supp := by
    filter_upwards [clocked_pair_carrier clock B.gamma_measurable hc hsync] with z hz
    rcases hz with hz|hz
    · exact hleg hz
    · apply href
      rw [reflectLeg_range]
      exact ⟨(starRingEnd ℂ) z,hz,by simp⟩
  have hνS : ∀ᵐ z ∂ν,z ∈ S.supp := hνR.mono (fun z hz => by rw [hs]; exact Or.inr hz)
  have hnS : ∀ᵐ z ∂D.nodeMeasure,z ∈ S.supp := hnR.mono (fun z hz => by rw [hs]; exact Or.inr hz)
  let hb := upperArc_exists_ball B.gamma_measurable B.gamma_continuous hchord
  let b := Classical.choose hb
  let A := Classical.choose (Classical.choose_spec hb)
  have hball : BallMajA (Energy.upperArc B.gamma B.a B.b) b A 1 :=
    Classical.choose_spec (Classical.choose_spec hb)
  have hσball : BallMajA (Energy.arcPair B.gamma B.a B.b+ν) (max b bν) (A+A+Aν) 1 :=
    BallArcAux.add (BallArcAux.enlarge (arcPair_ballMajA hball) (le_max_left _ _) le_rfl)
      (BallArcAux.enlarge hνball (le_max_right _ _) le_rfl)
  haveI := SolvesAux.finite_of_ball hball
  haveI := SolvesAux.finite_of_ball (ballMajA_conjugate hball)
  haveI := SolvesAux.finite_of_ball (arcPair_ballMajA hball)
  haveI := SolvesAux.finite_of_ball hνball
  have hhol := physicalSystemWithReal_hol leg hJ hup (fun τ => clock.p τ/(Real.pi:ℂ)) (clock.p_hol.div_const _) R hR hvertex
    (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ))
    (fun z hi hz => physicalTheta_differentiableAt leg h.η_pos ha hJ (continuedPotential_hol hΘ) hz hi) hAxis
  refine ⟨max b bν,A+A+Aν,hσball,ae_add_measure_iff.mpr ⟨harc,hνS⟩,hnS,?_,hhol,
    physicalSystemWithReal_jumps leg hJ hup (fun τ => clock.p τ/(Real.pi:ℂ)) (clock.p_hol.div_const _) R hR hvertex _ hArc hReal,?_⟩
  · intro z hz
    have hzR : z ∉ R.supp := fun hh => hz (by rw [hs]; exact Or.inr hh)
    have haT := clocked_pair_cauchy clock B.gamma_measurable B.le hc hsync S.isClosed_supp hleg href hz
    have hsum := cauchyTransform_add (Energy.arcPair B.gamma B.a B.b) ν z
      (cauchy_kernel_integrable S.isClosed_supp harc hz)
      (cauchy_kernel_integrable S.isClosed_supp hνS hz)
    change (physicalSystemWithReal leg hJ hup _ _ R hR hvertex).T z= _
    rw [physicalSystemWithReal_transform,haT,hrealT z hzR,hsum]
    ring
  · intro a _
    exact cover_field_endGrowth S d h hu hΘ hexp leg J ha hJ hleg href hhol.continuousOn a
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.clocked_system_analytic_data
