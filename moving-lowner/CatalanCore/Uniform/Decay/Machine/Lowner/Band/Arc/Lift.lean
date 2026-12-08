module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Tip
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Endpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Regularity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.AnalyticGluing
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)

noncomputable def timeC (b : Bool) (ζ : ℂ) : ℂ := (F.bound:ℂ)*shapeC b ζ
 theorem timeC_real (b : Bool) (σ : ℝ) : F.timeC b (σ:ℂ)=(F.time b σ:ℂ) := by
  simp only [timeC,time,clock,shapeC_real,Complex.ofReal_mul]
 theorem timeC_analytic (b : Bool) (ζ : ℂ) : AnalyticAt ℂ (F.timeC b) ζ := by
  cases b
  · change AnalyticAt ℂ (fun z : ℂ => (F.bound:ℂ)*(4*z^3-3*z^4)) ζ; fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (F.bound:ℂ)*(10*z^3-15*z^4+6*z^5)) ζ; fun_prop

 theorem interior_germ (b : Bool) (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (σ:ℂ) ∧
      F.lift b =ᶠ[𝓝 σ] (fun τ => g (τ:ℂ)) := by
  obtain ⟨g,hga,hgd,heq⟩ := A.local_analytic_chart hhol hreg (F.time_mem b hσ)
  let q : ℂ → ℂ := fun z => g (F.timeC b z)
  have hqa : AnalyticAt ℂ q (σ:ℂ) := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := F.timeC b)
      (show AnalyticAt ℂ g (F.timeC b (σ:ℂ)) by rw [F.timeC_real]; exact hga)
      (F.timeC_analytic b (σ:ℂ))
  refine ⟨q,hqa,?_⟩
  have ht : ContinuousAt (F.time b) σ := by
    rw [show F.time b=clock b F.bound from by funext τ; rfl]
    exact (clock_hasDerivAt b F.bound σ).continuousAt
  filter_upwards [ht.tendsto.eventually heq,isOpen_Ioo.mem_nhds hσ] with τ hτ hτI
  rw [F.lift_inner b hτI]
  dsimp only [inner,q]
  rw [F.timeC_real]
  exact hτ

structure AnalyticLift (b : Bool) where
  map : ℂ → ℂ
  domain : Set ℂ
  open_domain : IsOpen domain
  contains : ∀ σ ∈ Icc (0:ℝ) 1, (σ:ℂ) ∈ domain
  analytic : AnalyticOnNhd ℂ map domain
  real_eq : ∀ σ ∈ Icc (0:ℝ) 1, map (σ:ℂ)=F.lift b σ

 theorem exists_analyticLift (d : Data) (h : d.Admissible) (b : Bool)
    (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z) (hord : analyticOrderAt W I=3)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0) {V : ℂ → ℂ}
    (hV : AnalyticAt ℂ V 0) (hV0 : V 0=(F.bound:ℂ)*I)
    (hVe : V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)))
    (hVord : analyticOrderAt (fun u => V u-V 0) 0=endOrder b) :
    Nonempty (F.AnalyticLift b) := by
  have hgerm : ∀ σ ∈ Icc (0:ℝ) 1, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (σ:ℂ) ∧
      F.lift b =ᶠ[𝓝[Icc (0:ℝ) 1] σ] (fun τ => g (τ:ℂ)) := by
    intro σ hσ
    by_cases hz : σ=0
    · subst σ
      obtain ⟨g,hga,hg0,hgd,heq⟩ := F.tip_chart b (hhol I (by norm_num)) hord
      exact ⟨g,by simpa only [Complex.ofReal_zero] using hga,heq⟩
    by_cases ho : σ=1
    · subst σ
      obtain ⟨u,hua,hu0,hud,heq⟩ := F.end_chart d h b hV hV0 hVe hVord
      exact ⟨endMap d F.point u,by simpa only [Complex.ofReal_one] using endMap_analytic d h F.point hua hu0,heq⟩
    have hi : σ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),lt_of_le_of_ne hσ.2 ho⟩
    obtain ⟨g,hga,heq⟩ := F.interior_germ b hhol hreg hi
    exact ⟨g,hga,heq.filter_mono nhdsWithin_le_nhds⟩
  obtain ⟨v,U,hU,hI,hv,he⟩ := Arc.glue_real_interval (F.lift b) hgerm
  exact ⟨⟨v,U,hU,hI,hv,he⟩⟩

namespace AnalyticLift
variable {F} {b : Bool} (L : F.AnalyticLift b)
 theorem tip : L.map 0=I := by simpa only [Complex.ofReal_zero,F.lift_zero] using L.real_eq 0 (by norm_num)
 theorem endpoint : L.map 1=(F.point:ℂ) := by simpa only [Complex.ofReal_one,F.lift_one] using L.real_eq 1 (by norm_num)
 theorem interior_eq {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : L.map (σ:ℂ)=F.inner b σ :=
    (L.real_eq σ (Ioo_subset_Icc_self hσ)).trans (F.lift_inner b hσ)
 theorem upper {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : L.map (σ:ℂ) ∈ upper := by
    rw [L.interior_eq hσ]
    exact (A.map _).property.1
 theorem level {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : W (L.map (σ:ℂ))=(F.time b σ:ℂ)*I := by
    rw [L.interior_eq hσ,F.inner_level b hσ]
 theorem nonzero {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) : L.map (σ:ℂ) ≠ 0 := by
    by_cases hz : σ=0
    · subst σ; simpa only [Complex.ofReal_zero,L.tip] using I_ne_zero
    by_cases ho : σ=1
    · subst σ; simpa only [Complex.ofReal_one,L.endpoint] using Complex.ofReal_ne_zero.mpr F.point_ne_zero
    exact CoverAux.upper_ne_zero (L.upper ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),lt_of_le_of_ne hσ.2 ho⟩)
end AnalyticLift
end FiniteEnd
#print axioms FiniteEnd.exists_analyticLift
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
