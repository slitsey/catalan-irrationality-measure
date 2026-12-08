module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightArc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.HeightLift
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set Complex Filter Topology
namespace RegularEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : Arc.FiniteEnd A)
 theorem heightArc_using (L : F.AnalyticLift) (hp : F.point ≠ 0) (hreal : F.point.im=0) {ξ η : ℝ} (hη : 0<η)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w)
    (hclosed : ContinuousOn (Band.continuedPotential W) Band.finiteClosedUpper) :
    ∃ B : HeightArc ξ η W F.point, B.a=0 ∧ B.b=F.bound ∧ B.lift=L.heightLift := by
  have hcont := L.heightLift_continuous hp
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
      change 0≤(CoverAux.deck F.point).im ∧ CoverAux.deck F.point ≠ 0
      constructor
      · simp [CoverAux.deck,Complex.inv_im,hreal]
      · exact neg_ne_zero.mpr (inv_ne_zero hp)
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
  let B : HeightArc ξ η W F.point := {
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
end RegularEnd
#print axioms RegularEnd.heightArc_using
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc



