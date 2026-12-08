module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.HeightArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLegWithLift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Clock
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Set Complex Filter Topology

 theorem exists_liftArc_chord_of_finiteEnd {ξ η j : ℝ} {charges : List (ℝ × ℝ)}
    {X : Type*} [TopologicalSpace X]
    {E : Arc.Ends (potential ξ η charges) X} {e : Fin 3}
    {A : Arc.LevelArc I E e} (F : Arc.FiniteEnd A)
    (hη : 0<η) (hm : Moments ξ η charges)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ (potential ξ η charges) z)
    (hord : analyticOrderAt (potential ξ η charges) I=3)
    (hreg : ∀ z ∈ Arc.PositiveLocus (potential ξ η charges), deriv (potential ξ η charges) z ≠ 0)
    (hodd : ∀ w ∈ CoverAux.upper, potential ξ η charges (CoverAux.deck w) = -potential ξ η charges w)
    (hend : CoverAux.deck F.point=(Primitive.w ξ η j:ℂ))
    (hext : F.extension F.point=potential ξ η charges F.point)
    (hoddEnd : potential ξ η charges (CoverAux.deck F.point) = -potential ξ η charges F.point)
    (hreal : F.point.im=0)
    (htan : (CoverAux.zPrime η F.point*((deriv F.extension F.point)⁻¹*I)).im<0) :
    ∃ B : Simple.LiftArc ξ η charges j, B.a=0 ∧ B.b=F.bound ∧
      ∃ K : ℝ, 0≤K ∧ ∀ s ∈ Icc B.a B.b, ∀ t ∈ Icc B.a B.b,
        |s-t|≤K*‖B.gamma s-B.gamma t‖ := by
  have hw : (Primitive.w ξ η j:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Primitive.w_positive ξ η j hη).ne'
  have hp : F.point ≠ 0 := by
    intro he
    have h := hend
    simp only [he,CoverAux.deck,inv_zero,neg_zero] at h
    exact hw h.symm
  obtain ⟨L⟩ := F.exists_analyticLift (by norm_num) hhol hord hreg
  obtain ⟨C,hCv⟩ := F.exists_clockedLeg_using L (ξ := ξ) hη (potential_I ξ η charges hη hm)
    hhol hord hreg hodd hp hreal htan
  have hs : potential ξ η charges (CoverAux.deck F.point)=-(F.bound:ℂ)*I := by
    rw [hoddEnd,←hext,F.extension_value]
    ring
  obtain ⟨B,ha,hb,hlift⟩ := liftArc_of_finiteEnd F L hη hm hhol hreg hodd hend hs
  obtain ⟨K,hK,hchord⟩ := C.clock_chord_bound hη F.positive
  have hproject (t : ℝ) (ht : t ∈ Icc (0:ℝ) F.bound) :
      B.gamma t=C.leg.γ (Arc.heightRoot F.bound t:ℂ) := by
    change CoverAux.projection ξ η (B.lift t)=_
    rw [hlift,Arc.FiniteEnd.AnalyticLift.heightLift,CoverAux.projection_deck]
    have hh := C.clocked.project (Arc.heightRoot F.bound t:ℂ)
      (C.leg.Icc_subset _ (Arc.heightRoot_mem F.bound t))
    simpa only [hCv] using hh
  refine ⟨B,ha,hb,K,hK,?_⟩
  intro s hs t ht
  rw [ha,hb] at hs ht
  have h := hchord (Arc.heightRoot F.bound s) (Arc.heightRoot_mem F.bound s)
    (Arc.heightRoot F.bound t) (Arc.heightRoot_mem F.bound t)
  rw [Arc.heightRoot_cube F.positive hs,Arc.heightRoot_cube F.positive ht,
    show F.bound-s-(F.bound-t)=-(s-t) from by ring,abs_neg,
    ←hproject s hs,←hproject t ht] at h
  exact h

#print axioms exists_liftArc_chord_of_finiteEnd
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

