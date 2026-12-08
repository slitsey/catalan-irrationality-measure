module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Construction
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

 theorem LevelArc.local_analytic_chart {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    {E : Ends W X} {e : Fin 3} (A : LevelArc c E e)
    (hhol : ∀ z, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {t : ℝ} (ht : t ∈ A.duration.interval) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t:ℂ) ∧
      HasDerivAt g ((deriv W (A.map t).val)⁻¹*I) (t:ℂ) ∧
      (fun u : ℝ => (A.map u).val) =ᶠ[𝓝 t] (fun u => g (u:ℂ)) := by
  let z := (A.map t).val
  have ha : AnalyticAt ℂ W z := hhol z (A.map t).property.1
  have hd : deriv W z ≠ 0 := hreg z (A.map t).property
  let r := ha.hasStrictDerivAt.localInverse W (deriv W z) z hd
  let g : ℂ → ℂ := fun u => r (u*I)
  have hlevel : W z = (t:ℂ)*I := A.level t ht
  have hr : AnalyticAt ℂ r ((t:ℂ)*I) := by
    rw [←hlevel]
    exact ha.analyticAt_localInverse hd
  have hrd : HasDerivAt r ((deriv W z)⁻¹) ((t:ℂ)*I) := by
    rw [←hlevel]
    exact (ha.hasStrictDerivAt.to_localInverse hd).hasDerivAt
  have hga : AnalyticAt ℂ g (t:ℂ) := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := fun u : ℂ => u*I) hr
      (analyticAt_id.fun_mul analyticAt_const)
  have hgd : HasDerivAt g ((deriv W z)⁻¹*I) (t:ℂ) := by
    simpa only [Function.comp_def,one_mul,id_eq] using
      hrd.comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const I)
  have hopen : IsOpen A.duration.interval := by cases A.duration <;> first | exact isOpen_Ioo | exact isOpen_Ioi
  have hc : ContinuousAt (fun u => (A.map u).val) t :=
    continuous_subtype_val.continuousAt.comp (A.continuous.continuousAt (hopen.mem_nhds ht))
  have hleft : ∀ᶠ u in 𝓝 t, r (W (A.map u).val) = (A.map u).val :=
    hc.tendsto.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)
  refine ⟨g,hga,hgd,?_⟩
  filter_upwards [hleft,hopen.mem_nhds ht] with u hu hui
  dsimp only [g]
  rw [←A.level u hui]
  exact hu.symm

 theorem LevelArc.hasDerivAt {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    {E : Ends W X} {e : Fin 3} (A : LevelArc c E e)
    (hhol : ∀ z, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {t : ℝ} (ht : t ∈ A.duration.interval) :
    HasDerivAt (fun u => (A.map u).val) ((deriv W (A.map t).val)⁻¹*I) t := by
  obtain ⟨g,hga,hgd,heq⟩ := A.local_analytic_chart hhol hreg ht
  exact hgd.comp_ofReal.congr_of_eventuallyEq heq

#print axioms LevelArc.local_analytic_chart
#print axioms LevelArc.hasDerivAt
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


