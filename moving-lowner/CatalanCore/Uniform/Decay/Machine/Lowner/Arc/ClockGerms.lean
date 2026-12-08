module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockBasic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClosedGerms
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.AnalyticGluing
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology
namespace FiniteEnd
variable {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc c E e} (F : FiniteEnd A)

 theorem tip_germ (hW : AnalyticAt ℂ W c) (hord : analyticOrderAt W c=3) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0=c ∧
      F.lift =ᶠ[𝓝[Icc (0:ℝ) 1] 0] (fun σ => g (σ:ℂ)) := by
  obtain ⟨g,hga,hg0,hgd,heq⟩ := cubic_clock_chart F.positive hW hord F.inner_continuous F.inner_tip
    (fun σ hσ => F.inner_level hσ)
  have he : F.lift =ᶠ[𝓝[>] (0:ℝ)] (fun σ => g (σ:ℂ)) := by
    have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [heq,self_mem_nhdsWithin,hs] with σ hσ h0 h1
    rw [F.lift_inner ⟨h0,h1⟩]
    exact hσ
  exact ⟨g,hga,hg0,right_germ_Icc he (by rw [F.lift_zero]; exact hg0.symm)⟩

 theorem end_time_chart :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (F.bound:ℂ) ∧ g (F.bound:ℂ)=F.point ∧
      HasDerivAt g ((deriv F.extension F.point)⁻¹*I) (F.bound:ℂ) ∧
      (fun t => (A.map t).val) =ᶠ[𝓝[<] F.bound] (fun t => g (t:ℂ)) := by
  have hwithin : Tendsto (fun t => (A.map t).val) (𝓝[<] F.bound)
      (𝓝[{z : ℂ | 0<z.im}] F.point) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨F.limit,Filter.Eventually.of_forall fun t => (A.map t).property.1⟩
  have hi : ∀ᶠ t in 𝓝[<] F.bound, t ∈ A.duration.interval := by
    simpa only [F.duration,Duration.terminalFilter] using A.duration.eventually_interval
  have hl : ∀ᶠ t in 𝓝[<] F.bound, F.extension (A.map t).val=(t:ℂ)*I := by
    filter_upwards [hwithin.eventually F.agrees,hi] with t he ht
    rw [he,A.level t ht]
  exact regular_endpoint_chart F.analytic F.noncritical F.limit
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hl

 theorem end_germ :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1=F.point ∧
      F.lift =ᶠ[𝓝[Icc (0:ℝ) 1] 1] (fun σ => g (σ:ℂ)) := by
  obtain ⟨g,hga,hgv,hgd,heq⟩ := F.end_time_chart
  let q : ℂ → ℂ := fun z => g (F.timeC z)
  have hqa : AnalyticAt ℂ q 1 := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := F.timeC)
      (show AnalyticAt ℂ g (F.timeC 1) by simpa [timeC] using hga)
      (show AnalyticAt ℂ F.timeC 1 by unfold timeC; fun_prop)
  have hqv : q 1=F.point := by simpa [q,timeC] using hgv
  have he : F.lift =ᶠ[𝓝[<] (1:ℝ)] (fun σ => q (σ:ℂ)) := by
    have hs : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [F.time_end.eventually heq,self_mem_nhdsWithin,hs] with σ hσ h1 h0
    rw [F.lift_inner ⟨h0,h1⟩]
    dsimp only [inner,q]
    rw [F.timeC_real]
    exact hσ
  exact ⟨q,hqa,hqv,left_germ_Icc he (by rw [F.lift_one]; exact hqv.symm)⟩

 theorem interior_germ (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (σ:ℂ) ∧
      F.lift =ᶠ[𝓝 σ] (fun x => g (x:ℂ)) := by
  obtain ⟨g,hga,hgd,heq⟩ := A.local_analytic_chart hhol hreg (F.time_mem hσ)
  let q : ℂ → ℂ := fun z => g (F.timeC z)
  have hqa : AnalyticAt ℂ q (σ:ℂ) := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := F.timeC)
      (show AnalyticAt ℂ g (F.timeC (σ:ℂ)) by rw [F.timeC_real]; exact hga)
      (show AnalyticAt ℂ F.timeC (σ:ℂ) by unfold timeC; fun_prop)
  refine ⟨q,hqa,?_⟩
  have ht : ContinuousAt F.time σ := by unfold time; fun_prop
  filter_upwards [ht.tendsto.eventually heq,isOpen_Ioo.mem_nhds hσ] with x hx hxI
  rw [F.lift_inner hxI]
  dsimp only [inner,q]
  rw [F.timeC_real]
  exact hx

 theorem exists_analytic_lift (hc : 0<c.im) (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hord : analyticOrderAt W c=3) (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) :
    ∃ (v : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
      (∀ σ ∈ Icc (0:ℝ) 1, (σ:ℂ) ∈ U) ∧ AnalyticOnNhd ℂ v U ∧
      (∀ σ ∈ Icc (0:ℝ) 1, v (σ:ℂ)=F.lift σ) := by
  apply glue_real_interval F.lift
  intro σ hσ
  by_cases hz : σ=0
  · subst σ
    obtain ⟨g,hga,hgv,heq⟩ := F.tip_germ (hhol c hc) hord
    exact ⟨g,hga,heq⟩
  by_cases ho : σ=1
  · subst σ
    obtain ⟨g,hga,hgv,heq⟩ := F.end_germ
    exact ⟨g,hga,heq⟩
  have hi : σ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),lt_of_le_of_ne hσ.2 ho⟩
  obtain ⟨g,hga,heq⟩ := F.interior_germ hhol hreg hi
  exact ⟨g,hga,heq.filter_mono nhdsWithin_le_nhds⟩
end FiniteEnd
#print axioms FiniteEnd.exists_analytic_lift
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
