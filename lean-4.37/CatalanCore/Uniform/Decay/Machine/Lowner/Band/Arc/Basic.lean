module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.End
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)

noncomputable def time (b : Bool) (σ : ℝ) : ℝ := clock b F.bound σ
noncomputable def inner (b : Bool) (σ : ℝ) : ℂ := (A.map (F.time b σ)).val
noncomputable def lift (b : Bool) (σ : ℝ) : ℂ :=
  if σ=0 then I else if σ=1 then (F.point:ℂ) else F.inner b σ

 theorem time_mem (b : Bool) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : F.time b σ ∈ A.duration.interval := by
  rw [F.duration]
  exact clock_mem_Ioo b F.positive hσ

 theorem time_tip (b : Bool) : Tendsto (F.time b) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc := (clock_hasDerivAt b F.bound 0).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    rw [show F.time b=clock b F.bound from by funext σ; rfl]
    simpa only [clock_zero] using hc
  · have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [self_mem_nhdsWithin,hsmall] with σ hσ hσ1
    exact (clock_mem_Ioo b F.positive ⟨hσ,hσ1⟩).1

 theorem time_end (b : Bool) : Tendsto (F.time b) (𝓝[<] (1:ℝ)) (𝓝[<] F.bound) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc := (clock_hasDerivAt b F.bound 1).continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds)
    rw [show F.time b=clock b F.bound from by funext σ; rfl]
    simpa only [clock_one] using hc
  · have hsmall : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [self_mem_nhdsWithin,hsmall] with σ hσ hσ0
    exact (clock_mem_Ioo b F.positive ⟨hσ0,hσ⟩).2

 theorem inner_continuous (b : Bool) : ContinuousOn (F.inner b) (Ioo (0:ℝ) 1) := by
  have hc : ContinuousOn (fun t => (A.map t).val) A.duration.interval :=
    continuous_subtype_val.comp_continuousOn A.continuous
  have ht : Continuous (F.time b) := continuous_iff_continuousAt.mpr (fun σ => (clock_hasDerivAt b F.bound σ).continuousAt)
  exact hc.comp ht.continuousOn (fun σ hσ => F.time_mem b hσ)

 theorem inner_tip (b : Bool) : Tendsto (F.inner b) (𝓝[>] (0:ℝ)) (𝓝 I) := A.tip.comp (F.time_tip b)
 theorem inner_end (b : Bool) : Tendsto (F.inner b) (𝓝[<] (1:ℝ)) (𝓝 (F.point:ℂ)) := F.limit.comp (F.time_end b)
 theorem inner_level (b : Bool) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    W (F.inner b σ)=(F.time b σ:ℂ)*I := A.level _ (F.time_mem b hσ)
 theorem lift_inner (b : Bool) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : F.lift b σ=F.inner b σ := by
  simp [lift,hσ.1.ne',ne_of_lt hσ.2]
 theorem lift_zero (b : Bool) : F.lift b 0=I := by simp [lift]
 theorem lift_one (b : Bool) : F.lift b 1=(F.point:ℂ) := by simp [lift]
end FiniteEnd
#print axioms FiniteEnd.inner_level
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc



