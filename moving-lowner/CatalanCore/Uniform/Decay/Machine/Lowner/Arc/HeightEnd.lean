module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockBasic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Geometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology
namespace FiniteEnd
variable {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc c E e} (F : FiniteEnd A)

 theorem extension_value : F.extension F.point=(F.bound:ℂ)*I := by
  have hm : Tendsto (fun t => (A.map t).val) (𝓝[<] F.bound)
      (𝓝[CoverAux.upper] F.point) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨F.limit,Filter.Eventually.of_forall (fun t => (A.map t).property.1)⟩
  have he : (fun t => F.extension (A.map t).val) =ᶠ[𝓝[<] F.bound]
      (fun t : ℝ => (t:ℂ)*I) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[<] F.bound, 0<t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds F.positive)
    filter_upwards [hm.eventually F.agrees,hpos,self_mem_nhdsWithin] with t ht ht0 htT
    rw [ht]
    apply A.level
    rw [F.duration]
    exact ⟨ht0,htT⟩
  have h1 := F.analytic.continuousAt.tendsto.comp F.limit
  have h2 : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[<] F.bound) (𝓝 ((F.bound:ℂ)*I)) :=
    (show Continuous (fun t : ℝ => (t:ℂ)*I) by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1 (h2.congr' he.symm)
end FiniteEnd
#print axioms FiniteEnd.extension_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

