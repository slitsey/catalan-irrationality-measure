module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightLift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Closed
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set Complex Filter Topology
/-- The deck-reversed arc, with its original height parameter and the continuous
boundary value of the Cover primitive. -/
structure HeightArc (ξ η : ℝ) (W : ℂ → ℂ) (endpoint : ℂ) where
  a : ℝ
  b : ℝ
  le : a≤b
  lift : ℝ → ℂ
  dLift : ℝ → ℂ
  measurable : Measurable lift
  continuous : ContinuousOn lift (Icc a b)
  closed : MapsTo lift (Icc a b) Band.finiteClosedUpper
  upper : ∀ t ∈ Ioo a b, 0<(lift t).im
  derivative : ∀ t ∈ Ioo a b, HasDerivAt lift (dLift t) t
  start : lift a=CoverAux.deck endpoint
  tip : lift b=I
  W_continuous : ContinuousOn (fun t => Band.continuedPotential W (lift t)) (Icc a b)
  W_derivative : ∀ t ∈ Ioo a b, HasDerivAt (fun t => W (lift t)) I t
  height : ∀ t ∈ Icc a b, Band.continuedPotential W (lift t)=((t-b:ℝ):ℂ)*I
  nonnegative : ∀ t ∈ Ioc a b, 0≤(CoverAux.projection ξ η (lift t)).im
namespace HeightArc
noncomputable def gamma {ξ η : ℝ} {W : ℂ → ℂ} {endpoint : ℂ}
    (B : HeightArc ξ η W endpoint) (t : ℝ) : ℂ := CoverAux.projection ξ η (B.lift t)
end HeightArc
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)
 theorem heightArc_using {b : Bool} (L : F.AnalyticLift b) {ξ η : ℝ} (hη : 0<η)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w)
    (hclosed : ContinuousOn (Band.continuedPotential W) Band.finiteClosedUpper) :
    ∃ B : HeightArc ξ η W (F.point:ℂ), B.a=0 ∧ B.b=F.bound ∧ B.lift=L.heightLift := by
  have hcont := L.heightLift_continuous
  have hu : ∀ t ∈ Ioc (0:ℝ) F.bound, L.heightLift t ∈ CoverAux.upper := by
    intro t ht
    by_cases he : t=F.bound
    · subst t; rw [L.heightLift_tip]; exact CoverAux.I_mem_upper
    exact L.heightLift_upper ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
  have hmaps : MapsTo L.heightLift (Icc (0:ℝ) F.bound) Band.finiteClosedUpper := by
    intro t ht
    by_cases hz : t=0
    · subst t
      rw [L.heightLift_start]
      change 0≤(CoverAux.deck (F.point:ℂ)).im ∧ CoverAux.deck (F.point:ℂ) ≠ 0
      constructor
      · simp [CoverAux.deck]
      · exact neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr F.point_ne_zero))
    have hh := hu t ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),ht.2⟩
    exact ⟨hh.le,CoverAux.upper_ne_zero hh⟩
  have hc : ContinuousOn (fun t => Band.continuedPotential W (L.heightLift t)) (Icc (0:ℝ) F.bound) :=
    hclosed.comp hcont.continuousOn hmaps
  have hW : ContinuousOn W CoverAux.upper := by
    intro z hz
    exact (hhol z hz).continuousAt.continuousWithinAt
  have heq : EqOn (fun t => Band.continuedPotential W (L.heightLift t))
      (fun t : ℝ => ((t-F.bound:ℝ):ℂ)*I) (Ioo (0:ℝ) F.bound) := by
    intro t ht
    change Band.continuedPotential W (L.heightLift t)=((t-F.bound:ℝ):ℂ)*I
    rw [Band.continuedPotential_eq hW (L.heightLift_upper ht)]
    exact L.heightLift_level_interior hodd ht
  have hheight := heq.of_subset_closure hc (by fun_prop) Ioo_subset_Icc_self
    (show Icc (0:ℝ) F.bound ⊆ closure (Ioo 0 F.bound) by rw [closure_Ioo F.positive.ne])
  let B : HeightArc ξ η W (F.point:ℂ) := {
    a := 0
    b := F.bound
    le := F.positive.le
    lift := L.heightLift
    dLift := deriv L.heightLift
    measurable := hcont.measurable
    continuous := hcont.continuousOn
    closed := hmaps
    upper := fun t ht => L.heightLift_upper ht
    derivative := fun t ht => (L.heightLift_differentiableAt hhol hreg ht).hasDerivAt
    start := L.heightLift_start
    tip := L.heightLift_tip
    W_continuous := hc
    W_derivative := fun t ht => L.heightLift_W_derivative hodd ht
    height := hheight
    nonnegative := fun t ht => (CoverAux.projection_mem_upper ξ hη (hu t ht)).le }
  exact ⟨B,rfl,rfl,rfl⟩
end FiniteEnd
#print axioms FiniteEnd.heightArc_using
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc


