module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Level
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Order
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Clock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterInverse
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux

/-- A finite selected band end; no analyticity of W in w at the end is assumed. -/
structure FiniteEnd {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
    {E : Arc.Ends W X} {e : Fin 3} (A : Arc.LevelArc I E e) where
  bound : ℝ
  positive : 0<bound
  duration : A.duration=Arc.Duration.finite bound positive
  point : ℝ
  point_ne_zero : point ≠ 0
  limit : Tendsto (fun t => (A.map t).val) (𝓝[<] bound) (𝓝 (point:ℂ))

namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)

 theorem exists_quarter_extension (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w=Θ w*zPrime d.η w)
    (hp : CoverAux.eval d.P (d.realProjection F.point:ℂ) ≠ 0)
    (h1 : d.realProjection F.point ≠ 1) (he : d.realProjection F.point ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection F.point:ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection F.point)=1) :
    ∃ K V : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0=Band.boundaryTrace Θ F.point ∧ deriv K 0 ≠ 0 ∧
      AnalyticAt ℂ V 0 ∧ V 0=(F.bound:ℂ)*I ∧
      V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)) ∧
      deriv V =ᶠ[𝓝 (0:ℂ)] (fun u => 2*u*K u) := by
  obtain ⟨θ,v,hθ,heθ,hθexp,hv⟩ := Band.uncharged_boundary_limits d h hΘ.continuousOn hW hexp hder
    F.point_ne_zero hp h1 he
  have hlim : Tendsto Θ (𝓝[upper] (F.point:ℂ)) (𝓝 (θ F.point)) :=
    (hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ
  have htrace : Band.boundaryTrace Θ F.point=θ F.point :=
    extendFrom_eq (Band.real_mem_closure_upper F.point) hlim
  obtain ⟨K,V,hK,hK0,hKd,hKe,hV,hVe,hVd⟩ := Band.simple_phase_potential_extension d h hW hexp hder
    F.point_ne_zero hp h1 he hH hc hlim
  let q : ℝ → ℂ := fun t => Band.quarterCoordinate d F.point (A.map t).val
  have hq0 : Tendsto q (𝓝[<] F.bound) (𝓝 (0:ℂ)) :=
    (Band.quarterCoordinate_tendsto d F.point_ne_zero).comp F.limit
  have hq : Tendsto q (𝓝[<] F.bound) (𝓝[Band.quarter] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hq0,Filter.Eventually.of_forall (fun t => Band.quarterCoordinate_mem d h F.point (A.map t).property.1)⟩
  have heq : (fun t => V (q t)) =ᶠ[𝓝[<] F.bound] (fun t : ℝ => (t:ℂ)*I) := by
    have hleft := F.limit.eventually (Band.quarterLift_coordinate_germ d h F.point_ne_zero)
    have hpos : ∀ᶠ t : ℝ in 𝓝[<] F.bound, 0<t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds F.positive)
    filter_upwards [hq.eventually hVe,hleft,hpos,self_mem_nhdsWithin] with t ht hlt ht0 htT
    rw [ht]
    dsimp only [q] at hlt ⊢
    rw [hlt]
    apply A.level
    rw [F.duration]
    exact ⟨ht0,htT⟩
  have h2 : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[<] F.bound) (𝓝 ((F.bound:ℂ)*I)) :=
    (show Continuous (fun t : ℝ => (t:ℂ)*I) by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hval : V 0=(F.bound:ℂ)*I := tendsto_nhds_unique (hV.continuousAt.tendsto.comp hq0) (h2.congr' heq.symm)
  exact ⟨K,V,hK,hK0.trans htrace.symm,hKd,hV,hval,hVe,hVd⟩

 theorem exists_end_germ (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w)=d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w=Θ w*zPrime d.η w)
    (hp : CoverAux.eval d.P (d.realProjection F.point:ℂ) ≠ 0)
    (h1 : d.realProjection F.point ≠ 1) (he : d.realProjection F.point ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection F.point:ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection F.point)=1) :
    ∃ (b : Bool) (V : ℂ → ℂ), AnalyticAt ℂ V 0 ∧ V 0=(F.bound:ℂ)*I ∧
      V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)) ∧
      analyticOrderAt (fun u => V u-V 0) 0=endOrder b := by
  obtain ⟨K,V,hK,hK0,hKd,hV,hV0,hVe,hVd⟩ := F.exists_quarter_extension d h hΘ hW hexp hder hp h1 he hH hc
  by_cases hz : K 0=0
  · exact ⟨true,V,hV,hV0,hVe,Band.cubic_order_of_phase hV hK hz hKd hVd⟩
  · exact ⟨false,V,hV,hV0,hVe,quadratic_order_of_phase hV hK hz hVd⟩
end FiniteEnd
#print axioms FiniteEnd.exists_end_germ
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
