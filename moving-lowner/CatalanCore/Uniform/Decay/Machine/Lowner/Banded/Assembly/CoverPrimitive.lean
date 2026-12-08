module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.CoverInfinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.RealTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverAnalytic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open LownerSheet CoverAux

/-- Construct the physical primitive data directly from the actual Cover,
its synchronized clock, the marked phase and the zero junction trace. -/
theorem cover_primitive_data {ι : Type} [Fintype ι] (S : LegSystem ι)
    (d : Data) (h : d.Admissible) (hu : Band.EndpointsUncharged d)
    (hN : d.N.natDegree≤d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2) (hr : Even d.roots.length)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀ w ∈ upper,Complex.exp (Θ w)=d.phaseExp w)
    (hW : DifferentiableOn ℂ W upper) (hW0 : W I=0)
    (hder : ∀ w ∈ upper,deriv W w=Θ w*zPrime d.η w)
    (hodd : ∀ w ∈ upper,W (deck w) = -W w)
    (hmark : Band.phaseInfinityValue d=(Real.pi:ℂ)*I)
    (leg : AnalyticLeg) (J : ℝ) (ha : leg.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I)
    (hJ : leg.γ 1=(J:ℂ)) (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (clock : ClockedLift leg d.ξ d.η W) (hcarrier : leg.range ⊆ S.supp)
    (hzero : (Band.continuedPotential W (rawRealSheet d.ξ d.η J)).re=0)
    {L : ℝ} (hL : L= -(Band.levelInfinityValue d).re) :
    PrimitiveData S (reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ)))
      (reflectedPotential leg d.ξ d.η J (Band.continuedPotential W)) L := by
  have hclosed := Band.continuedPotential_continuous d h hu hΘ hW hexp hder
  have hboundary : ∀ x : ℝ,x≠0 → ContinuousWithinAt (Band.continuedPotential W) upper (x:ℂ) :=
    fun x hx => continuedPotential_boundary hclosed hx
  have hoddC := continuedPotential_odd hW hodd
  have hjneg : (Band.continuedPotential W (deck (rawRealSheet d.ξ d.η J))).re=0 := by
    rw [boundary_deck_at_raw h.η_pos hoddC hboundary,Complex.neg_re,hzero,neg_zero]
  have hc := upperPotential_continuousOn_closedUpper leg h.η_pos ha hJ hup
    (continuedPotential_hol hW) (continuedPotential_zero hW hW0) hoddC
    (clock.continued hW) hboundary hzero hjneg
  refine ⟨reflectedPotential_continuous _ _ _ _ _ hc,reflectedPotential_reflection _ _ _ _ _,?_,?_⟩
  · intro z hi hz
    have hzL : z ∉ leg.range := fun hh => hz (hcarrier hh)
    have hdc : ∀ w ∈ upper,HasDerivAt (Band.continuedPotential W)
        (Band.continuedPotential Θ w*deriv (projection d.ξ d.η) w) w := by
      intro w hw
      rw [Band.continuedPotential_eq hΘ.continuousOn hw,(hasDerivAt_projection d.ξ d.η hw).deriv]
      have hh := Band.continuedPotential_hasDerivAt hW hw
      rw [hder w hw] at hh
      exact hh
    have hg : reflectedField (physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ)) z+
        (Real.pi:ℂ)*I=physicalTheta leg d.ξ d.η J (Band.continuedPotential Θ) z := by
      rw [reflectedField_upper _ hi.le,sub_add_cancel]
    rw [hg]
    exact reflectedPotential_hasFDerivAt leg h.η_pos ha hJ hdc hi hzL
  · exact (cover_infinity_limits d h hN hD hr hΘ hΘ0 hexp hW hW0 hder hmark
      leg J ha hJ hup hL).2.2
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.cover_primitive_data
