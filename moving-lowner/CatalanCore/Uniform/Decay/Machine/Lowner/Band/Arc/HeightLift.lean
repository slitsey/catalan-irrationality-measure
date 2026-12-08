module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.TimeInverse
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Geometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set Complex Filter Topology
open Lowner.Arc
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc I E e} {F : FiniteEnd A}
namespace AnalyticLift
variable {b : Bool} (L : F.AnalyticLift b)

/-- The reversed deck lift, in the height parameter t in [0,T]. -/
noncomputable def heightLift (t : ℝ) : ℂ :=
  CoverAux.deck (L.map (parameter b F.positive (F.bound-t) : ℂ))

 theorem heightLift_continuous : Continuous L.heightLift := by
  have hσ : Continuous (fun r : ℝ => (parameter b F.positive (F.bound-r) : ℂ)) :=
    Complex.continuous_ofReal.comp ((parameter_continuous b F.positive).comp (continuous_const.sub continuous_id))
  have hm : Continuous (fun r : ℝ => L.map (parameter b F.positive (F.bound-r):ℂ)) :=
    L.analytic.continuousOn.comp_continuous hσ (fun r => L.contains _ (parameter_mem b F.positive (F.bound-r)))
  have hn : ∀ r : ℝ, L.map (parameter b F.positive (F.bound-r):ℂ) ≠ 0 :=
    fun r => L.nonzero (parameter_mem b F.positive (F.bound-r))
  exact (hm.inv₀ hn).neg
 theorem heightLift_start : L.heightLift 0=CoverAux.deck F.point := by
  simp only [heightLift,sub_zero,parameter_end b F.positive,Complex.ofReal_one,L.endpoint]
 theorem heightLift_tip : L.heightLift F.bound=I := by
  simp only [heightLift,sub_self,parameter_zero b F.positive,Complex.ofReal_zero,L.tip,CoverAux.deck_I]

 theorem heightLift_interior {t : ℝ} (ht : t ∈ Ioo (0:ℝ) F.bound) :
    L.heightLift t=CoverAux.deck (A.map (F.bound-t)).val := by
  rw [heightLift,L.interior_eq (parameter_interior b F.positive ⟨by linarith [ht.2],by linarith [ht.1]⟩)]
  unfold inner time
  rw [clock_parameter b F.positive ⟨by linarith [ht.2],by linarith [ht.1]⟩]

 theorem heightLift_upper {t : ℝ} (ht : t ∈ Ioo (0:ℝ) F.bound) :
    L.heightLift t ∈ CoverAux.upper := by
  exact CoverAux.deck_mem_upper (L.upper (parameter_interior b F.positive ⟨by linarith [ht.2],by linarith [ht.1]⟩))

 theorem heightLift_differentiableAt
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) F.bound) :
    DifferentiableAt ℝ L.heightLift t := by
  have hr : F.bound-t ∈ A.duration.interval := by
    rw [F.duration]
    constructor <;> linarith [ht.1,ht.2]
  have ha := A.hasDerivAt hhol hreg hr
  have htder : HasDerivAt (fun r : ℝ => F.bound-r) (-1) t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_sub F.bound
  have hd := ha.scomp t htder
  have hu : (A.map (F.bound-t)).val ∈ CoverAux.upper := (A.map _).property.1
  have hh := (CoverAux.hasDerivAt_deck hu).scomp t hd
  have heq : L.heightLift =ᶠ[𝓝 t]
      (fun r => CoverAux.deck (A.map (F.bound-r)).val) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact L.heightLift_interior hr
  exact (hh.congr_of_eventuallyEq heq).differentiableAt

 theorem heightLift_level_interior
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) F.bound) :
    W (L.heightLift t)=((t-F.bound:ℝ):ℂ)*I := by
  rw [heightLift_interior L ht,hodd _ (A.map _).property.1]
  have hr : F.bound-t ∈ A.duration.interval := by
    rw [F.duration]
    constructor <;> linarith [ht.1,ht.2]
  rw [A.level _ hr]
  push_cast
  ring

 theorem heightLift_W_derivative
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) F.bound) :
    HasDerivAt (fun r => W (L.heightLift r)) I t := by
  have hd : HasDerivAt (fun r : ℝ => ((r-F.bound:ℝ):ℂ)*I) I t := by
    convert (((hasDerivAt_id t).sub_const F.bound).ofReal_comp.mul_const I) using 1 <;>
      simp [id_eq]
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact L.heightLift_level_interior hodd hr

end AnalyticLift
end FiniteEnd
#print axioms FiniteEnd.AnalyticLift.heightLift_differentiableAt
#print axioms FiniteEnd.AnalyticLift.heightLift_W_derivative
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc





