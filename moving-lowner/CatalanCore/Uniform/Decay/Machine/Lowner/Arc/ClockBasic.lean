module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.CubicClock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.EndpointChart
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

/-- A finite level arc with a noncritical analytic continuation at its end. -/
structure FiniteEnd {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    {E : Ends W X} {e : Fin 3} (A : LevelArc c E e) where
  bound : ℝ
  positive : 0<bound
  duration : A.duration=Duration.finite bound positive
  point : ℂ
  limit : Tendsto (fun t => (A.map t).val) (𝓝[<] bound) (𝓝 point)
  extension : ℂ → ℂ
  analytic : AnalyticAt ℂ extension point
  noncritical : deriv extension point ≠ 0
  agrees : extension =ᶠ[𝓝[{z : ℂ | 0<z.im}] point] W

namespace FiniteEnd
variable {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc c E e} (F : FiniteEnd A)

noncomputable def time (σ : ℝ) : ℝ := F.bound*σ^3
noncomputable def timeC (σ : ℂ) : ℂ := (F.bound:ℂ)*σ^3
noncomputable def inner (σ : ℝ) : ℂ := (A.map (F.time σ)).val
noncomputable def lift (σ : ℝ) : ℂ := if σ=0 then c else if σ=1 then F.point else F.inner σ

 theorem time_mem {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : F.time σ ∈ A.duration.interval := by
  rw [F.duration]
  change 0<F.bound*σ^3 ∧ F.bound*σ^3<F.bound
  refine ⟨mul_pos F.positive (pow_pos hσ.1 3),?_⟩
  simpa only [mul_one] using mul_lt_mul_of_pos_left (pow_lt_one₀ hσ.1.le hσ.2 (by norm_num : (3:ℕ)≠0)) F.positive

 theorem timeC_real (σ : ℝ) : F.timeC (σ:ℂ)=(F.time σ:ℂ) := by simp [time,timeC]

 theorem time_tip : Tendsto F.time (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc : ContinuousAt F.time 0 := (show Continuous F.time by unfold time; fun_prop).continuousAt
    simpa [time] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact mul_pos F.positive (pow_pos hσ 3)

 theorem time_end : Tendsto F.time (𝓝[<] (1:ℝ)) (𝓝[<] F.bound) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc : ContinuousAt F.time 1 := (show Continuous F.time by unfold time; fun_prop).continuousAt
    simpa [time] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hp : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [self_mem_nhdsWithin,hp] with σ hσ hσ0
    have hh := F.time_mem ⟨hσ0,hσ⟩
    rw [F.duration] at hh
    exact hh.2

 theorem inner_continuous : ContinuousOn F.inner (Ioo (0:ℝ) 1) := by
  have hc : ContinuousOn (fun t => (A.map t).val) A.duration.interval :=
    continuous_subtype_val.comp_continuousOn A.continuous
  exact hc.comp (show ContinuousOn F.time (Ioo (0:ℝ) 1) by unfold time; fun_prop)
    (fun σ hσ => F.time_mem hσ)

 theorem inner_tip : Tendsto F.inner (𝓝[>] (0:ℝ)) (𝓝 c) := A.tip.comp F.time_tip
 theorem inner_end : Tendsto F.inner (𝓝[<] (1:ℝ)) (𝓝 F.point) := F.limit.comp F.time_end

 theorem inner_level {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    W (F.inner σ)=((F.bound:ℂ)*I)*(σ:ℂ)^3 := by
  rw [inner,A.level _ (F.time_mem hσ)]
  simp only [time,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

 theorem lift_inner {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : F.lift σ=F.inner σ := by
  simp [lift,hσ.1.ne',ne_of_lt hσ.2]
 theorem lift_zero : F.lift 0=c := by simp [lift]
 theorem lift_one : F.lift 1=F.point := by simp [lift]
end FiniteEnd
#print axioms FiniteEnd.inner_level
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

