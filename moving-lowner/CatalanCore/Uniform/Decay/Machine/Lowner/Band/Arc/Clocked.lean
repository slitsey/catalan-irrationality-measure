module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Jets
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
open CatalanCore.Uniform.Decay.Machine.LownerSheet

/-- The band endpoint is quadratic in the analytic parameter. Its first
parameter derivative vanishes; no false regular-end tangent field is imposed. -/
structure ClockedLeg (ξ η : ℝ) (W : ℂ → ℂ) (T : ℝ) (endpoint : ℂ) (b : Bool) where
  leg : AnalyticLeg
  clocked : ClockedLift leg ξ η W
  tip : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I
  finish : leg.γ 1=projection ξ η endpoint
  upper : ∀ σ ∈ Ico (0:ℝ) 1, 0<(leg.γ (σ:ℂ)).im
  lift_tip : clocked.v 0=I
  lift_end : clocked.v 1=endpoint
  clock_eq : ∀ σ : ℝ, clocked.clock σ=clock b T σ
  lift_deriv_tip : deriv clocked.v 0 ≠ 0
  end_coordinate : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=0 ∧ deriv u 0 ≠ 0 ∧
    (fun ζ => leg.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => leg.γ 1+(u ζ)^2)

noncomputable def clockDensityC (b : Bool) (T : ℝ) (ζ : ℂ) : ℂ :=
  if b then 30*(T:ℂ)*ζ^2*(1-ζ)^2 else 12*(T:ℂ)*ζ^2*(1-ζ)
 theorem clockDensityC_real (b : Bool) (T σ : ℝ) :
    clockDensityC b T (σ:ℂ)=(clockDensity b T σ:ℂ) := by
  cases b <;> simp [clockDensityC,clockDensity]
 theorem clockDensityC_hol (b : Bool) (T : ℝ) (U : Set ℂ) : DifferentiableOn ℂ (clockDensityC b T) U := by
  cases b
  · change DifferentiableOn ℂ (fun ζ : ℂ => 12*(T:ℂ)*ζ^2*(1-ζ)) U; fun_prop
  · change DifferentiableOn ℂ (fun ζ : ℂ => 30*(T:ℂ)*ζ^2*(1-ζ)^2) U; fun_prop

namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)

 theorem exists_clockedLeg_using (d : Data) (h : d.Admissible) (b : Bool) (L : F.AnalyticLift b)
    (hW0 : W I=0) (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z) (hord : analyticOrderAt W I=3)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w) {V : ℂ → ℂ}
    (hV : AnalyticAt ℂ V 0) (hV0 : V 0=(F.bound:ℂ)*I)
    (hVe : V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)))
    (hVord : analyticOrderAt (fun u => V u-V 0) 0=endOrder b) :
    ∃ C : ClockedLeg d.ξ d.η W F.bound (F.point:ℂ) b, C.clocked.v=L.map := by
  let U := interior (L.domain ∩ {z | L.map z ≠ 0})
  have hU : ∀ σ ∈ Icc (0:ℝ) 1, (σ:ℂ) ∈ U := by
    intro σ hσ
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.inter_mem (L.open_domain.mem_nhds (L.contains σ hσ))
      ((L.analytic _ (L.contains σ hσ)).continuousAt.eventually_ne (L.nonzero hσ))
  have hsub : U ⊆ L.domain ∩ {z | L.map z ≠ 0} := interior_subset
  let γ : ℂ → ℂ := fun z => projection d.ξ d.η (L.map z)
  have hγ : DifferentiableOn ℂ γ U := by
    intro z hz
    have hp : AnalyticAt ℂ (projection d.ξ d.η) (L.map z) := by
      unfold projection
      exact analyticAt_const.fun_add (analyticAt_const.fun_mul
        (analyticAt_id.fun_sub (analyticAt_id.inv (hsub hz).2)))
    exact (AnalyticAt.comp (f := L.map) hp (L.analytic _ (hsub hz).1)).differentiableAt.differentiableWithinAt
  have hinj : InjOn (fun σ : ℝ => γ (σ:ℂ)) (Icc (0:ℝ) 1) := by
    intro σ hσ τ hτ heq
    apply F.project_simple b h.η_pos hW0 hodd hσ hτ
    simpa only [γ,L.real_eq σ hσ,L.real_eq τ hτ] using heq
  let leg : AnalyticLeg := ⟨γ,U,isOpen_interior,hU,hγ,
    fun σ hσ => AnalyticLift.project_deriv_ne_zero F b L h.η_pos hW0 hhol hreg hσ,hinj⟩
  let C : ClockedLift leg d.ξ d.η W := {
    v := L.map
    v_hol := fun z hz => (L.analytic z (hsub hz).1).differentiableAt.differentiableWithinAt
    clock := F.time b
    p := clockDensityC b F.bound
    p_hol := clockDensityC_hol b F.bound U
    p_real := fun σ _ => by rw [clockDensityC_real,Complex.ofReal_im]
    p_nonneg := fun σ hσ => by rw [clockDensityC_real,Complex.ofReal_re]; exact clockDensity_nonnegative b F.positive hσ
    p_pos := fun σ hσ => by rw [clockDensityC_real,Complex.ofReal_re]; exact clockDensity_positive b F.positive hσ
    clock_deriv := fun σ _ => by
      rw [clockDensityC_real,Complex.ofReal_re]
      rw [show F.time b=clock b F.bound from by funext τ; rfl]
      exact clock_hasDerivAt b F.bound σ
    clock_zero := by simp [time,clock_zero]
    v_upper := fun σ hσ => L.upper hσ
    project := fun _ _ => rfl
    level := fun σ hσ => L.level hσ }
  have htip : leg.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I := by
    change projection d.ξ d.η (L.map 0)=_
    rw [L.tip,projection_I]
  have hfinish : leg.γ 1=projection d.ξ d.η (F.point:ℂ) := by
    change projection d.ξ d.η (L.map 1)=_
    rw [L.endpoint]
  have hup : ∀ σ ∈ Ico (0:ℝ) 1, 0<(leg.γ (σ:ℂ)).im := by
    intro σ hσ
    change 0<(projection d.ξ d.η (L.map (σ:ℂ))).im
    rw [L.real_eq σ ⟨hσ.1,hσ.2.le⟩]
    exact projection_mem_upper d.ξ h.η_pos (F.lift_upper_Ico b hσ)
  have hend : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=0 ∧ deriv u 0 ≠ 0 ∧
      (fun ζ => leg.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => leg.γ 1+(u ζ)^2) := by
    obtain ⟨u,hua,hu0,hud,heq⟩ := L.end_coordinate d h hV hV0 hVe hVord
    have hc : leg.γ 1=(d.realProjection F.point:ℂ) := by
      rw [hfinish]
      exact d.z_ofReal F.point
    refine ⟨u,hua,hu0,hud,?_⟩
    rw [hc]
    exact heq
  exact ⟨⟨leg,C,htip,hfinish,hup,L.tip,L.endpoint,fun _ => rfl,
    L.tip_deriv_ne_zero (hhol I (by norm_num)) hord,hend⟩,rfl⟩
end FiniteEnd
#print axioms FiniteEnd.exists_clockedLeg_using
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
