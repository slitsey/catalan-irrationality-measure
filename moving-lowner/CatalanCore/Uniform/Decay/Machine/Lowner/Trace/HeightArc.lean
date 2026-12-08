module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.HeightLift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.HeightEnd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Arc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Set Complex Filter Topology

 theorem liftArc_of_finiteEnd {ξ η j : ℝ} {charges : List (ℝ × ℝ)}
    {X : Type*} [TopologicalSpace X]
    {E : Arc.Ends (potential ξ η charges) X} {e : Fin 3}
    {A : Arc.LevelArc I E e} (F : Arc.FiniteEnd A) (L : F.AnalyticLift)
    (hη : 0<η) (hm : Moments ξ η charges)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ (potential ξ η charges) z)
    (hreg : ∀ z ∈ Arc.PositiveLocus (potential ξ η charges), deriv (potential ξ η charges) z ≠ 0)
    (hodd : ∀ w ∈ CoverAux.upper, potential ξ η charges (CoverAux.deck w) = -potential ξ η charges w)
    (hend : CoverAux.deck F.point=(Primitive.w ξ η j:ℂ))
    (hstart : potential ξ η charges (CoverAux.deck F.point)=-(F.bound:ℂ)*I) :
    ∃ B : Simple.LiftArc ξ η charges j, B.a=0 ∧ B.b=F.bound ∧ B.lift=L.heightLift := by
  have hw : (Primitive.w ξ η j:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Primitive.w_positive ξ η j hη).ne'
  have hp : F.point ≠ 0 := by
    intro he
    have h := hend
    simp only [he,CoverAux.deck,inv_zero,neg_zero] at h
    exact hw h.symm
  have hcont := L.heightLift_continuous hp
  have hlevel : ∀ t ∈ Icc (0:ℝ) F.bound,
      potential ξ η charges (L.heightLift t)=((t-F.bound:ℝ):ℂ)*I := by
    intro t ht
    by_cases hz : t=0
    · subst t
      rw [L.heightLift_start,hstart]
      push_cast
      ring
    by_cases he : t=F.bound
    · subst t
      rw [L.heightLift_tip,potential_I ξ η charges hη hm]
      simp
    exact L.heightLift_level_interior hodd
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),lt_of_le_of_ne ht.2 he⟩
  have hu : ∀ t ∈ Ioc (0:ℝ) F.bound, L.heightLift t ∈ CoverAux.upper := by
    intro t ht
    by_cases he : t=F.bound
    · subst t; rw [L.heightLift_tip]; exact CoverAux.I_mem_upper
    exact L.heightLift_upper ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
  let B : Simple.LiftArc ξ η charges j := {
    a := 0
    b := F.bound
    le := F.positive.le
    lift := L.heightLift
    dLift := deriv L.heightLift
    measurable := hcont.measurable
    continuous := hcont.continuousOn
    closed := by
      intro t ht
      by_cases hz : t=0
      · subst t
        rw [L.heightLift_start,hend]
        exact ⟨by simp,hw⟩
      have h := hu t ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),ht.2⟩
      exact ⟨le_of_lt h,CoverAux.upper_ne_zero h⟩
    upper := fun t ht => L.heightLift_upper ht
    derivative := fun t ht => (L.heightLift_differentiableAt hhol hreg ht).hasDerivAt
    start := L.heightLift_start.trans hend
    tip := L.heightLift_tip
    moments := hm
    W_continuous := by
      apply (show ContinuousOn (fun t : ℝ => ((t-F.bound:ℝ):ℂ)*I) (Icc (0:ℝ) F.bound) by fun_prop).congr
      intro t ht
      exact hlevel t ht
    W_derivative := fun t ht => L.heightLift_W_derivative hodd ht
    nonnegative := fun t ht => (CoverAux.projection_mem_upper ξ hη (hu t ht)).le }
  exact ⟨B,rfl,rfl,rfl⟩

 theorem exists_liftArc_of_finiteEnd {ξ η j : ℝ} {charges : List (ℝ × ℝ)}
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
    (hoddEnd : potential ξ η charges (CoverAux.deck F.point) = -potential ξ η charges F.point) :
    ∃ B : Simple.LiftArc ξ η charges j, B.a=0 ∧ B.b=F.bound := by
  obtain ⟨L⟩ := F.exists_analyticLift (by norm_num) hhol hord hreg
  have hs : potential ξ η charges (CoverAux.deck F.point)=-(F.bound:ℂ)*I := by
    rw [hoddEnd,←hext,F.extension_value]
    ring
  obtain ⟨B,ha,hb,hl⟩ := liftArc_of_finiteEnd F L hη hm hhol hreg hodd hend hs
  exact ⟨B,ha,hb⟩

#print axioms exists_liftArc_of_finiteEnd
#print axioms liftArc_of_finiteEnd
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

