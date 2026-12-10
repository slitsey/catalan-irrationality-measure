module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLeg
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology
open CatalanCore.Uniform.Decay.Machine.LownerSheet
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc I E e} (F : FiniteEnd A)

 theorem exists_clockedLeg_using (L : F.AnalyticLift) {ξ η : ℝ} (hη : 0<η) (hW0 : W I=0)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z) (hord : analyticOrderAt W I=3)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w)
    (hpoint : F.point ≠ 0) (hreal : F.point.im=0)
    (htan : (CoverAux.zPrime η F.point*((deriv F.extension F.point)⁻¹*I)).im<0) :
    ∃ C : ClockedLeg ξ η W F.bound F.point, C.clocked.v=L.map := by
  let U := interior (L.domain ∩ {z | L.map z ≠ 0})
  have hU : ∀ σ ∈ Icc (0:ℝ) 1, (σ:ℂ) ∈ U := by
    intro σ hσ
    apply mem_interior_iff_mem_nhds.mpr
    have hv := (L.analytic _ (L.contains σ hσ)).continuousAt.eventually_ne
      (L.nonzero hσ I_ne_zero hpoint)
    exact Filter.inter_mem (L.open_domain.mem_nhds (L.contains σ hσ)) hv
  have hsub : U ⊆ L.domain ∩ {z | L.map z ≠ 0} := interior_subset
  let γ : ℂ → ℂ := fun z => CoverAux.projection ξ η (L.map z)
  have hγ : DifferentiableOn ℂ γ U := by
    intro z hz
    have hn := (hsub hz).2
    have hp : AnalyticAt ℂ (CoverAux.projection ξ η) (L.map z) := by
      unfold CoverAux.projection
      exact analyticAt_const.fun_add (analyticAt_const.fun_mul
        (analyticAt_id.fun_sub (analyticAt_id.inv hn)))
    have hg := AnalyticAt.comp (f := L.map) hp (L.analytic _ (hsub hz).1)
    exact hg.differentiableAt.differentiableWithinAt
  have hinj : InjOn (fun σ : ℝ => γ (σ:ℂ)) (Icc (0:ℝ) 1) := by
    intro σ hσ τ hτ heq
    apply F.project_simple hη hW0 hodd hreal hσ hτ
    simpa only [γ,L.real_eq σ hσ,L.real_eq τ hτ] using heq
  let leg : AnalyticLeg := ⟨γ,U,isOpen_interior,hU,hγ,
    fun σ hσ => AnalyticLift.project_deriv_ne_zero F L hη hW0 hhol hreg hσ,hinj⟩
  let p : ℂ → ℂ := fun z => ((3*F.bound:ℝ):ℂ)*z^2
  have hpr (σ : ℝ) : p (σ:ℂ)=((3*F.bound*σ^2:ℝ):ℂ) := by simp [p]
  have hpRe (σ : ℝ) : (p (σ:ℂ)).re=3*F.bound*σ^2 := by rw [hpr,Complex.ofReal_re]
  let C : ClockedLift leg ξ η W := {
    v := L.map
    v_hol := fun z hz => (L.analytic z (hsub hz).1).differentiableAt.differentiableWithinAt
    clock := F.time
    p := p
    p_hol := by unfold p; fun_prop
    p_real := fun σ _ => by rw [hpr,Complex.ofReal_im]
    p_nonneg := fun σ _ => by rw [hpRe]; exact mul_nonneg (mul_nonneg (by norm_num) F.positive.le) (sq_nonneg σ)
    p_pos := fun σ hσ => by rw [hpRe]; exact mul_pos (mul_pos (by norm_num) F.positive) (sq_pos_of_pos hσ.1)
    clock_deriv := fun σ _ => by rw [hpRe]; exact F.time_hasDerivAt σ
    clock_zero := by simp [time]
    v_upper := fun σ hσ => L.upper hσ
    project := fun _ _ => rfl
    level := fun σ hσ => L.level hσ }
  have htip : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I := by
    change CoverAux.projection ξ η (L.map 0)=_
    rw [L.tip,CoverAux.projection_I]
  have hfinish : leg.γ 1=CoverAux.projection ξ η F.point := by
    change CoverAux.projection ξ η (L.map 1)=_
    rw [L.endpoint]
  have hup : ∀ σ ∈ Ico (0:ℝ) 1, 0<(leg.γ (σ:ℂ)).im := by
    intro σ hσ
    change 0<(CoverAux.projection ξ η (L.map (σ:ℂ))).im
    rw [L.real_eq σ ⟨hσ.1,hσ.2.le⟩]
    exact CoverAux.projection_mem_upper ξ hη (F.lift_upper_Ico hσ)
  exact ⟨⟨leg,C,htip,hfinish,hup,L.project_endpoint_im_neg ξ η hpoint htan,L.tip,L.endpoint,fun _ => rfl,
    L.tip_derivative_ne_zero (hhol I (by norm_num)) hord,
    L.complex_level_tip (hhol I (by norm_num))⟩,rfl⟩
end FiniteEnd
#print axioms FiniteEnd.exists_clockedLeg_using
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
