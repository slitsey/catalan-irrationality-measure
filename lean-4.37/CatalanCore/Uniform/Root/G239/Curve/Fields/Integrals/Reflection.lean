module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Boundary
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex
open scoped ComplexConjugate

 theorem analyticAt_conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) (conj x) := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have hc : Tendsto conj (𝓝 (conj x)) (𝓝 x) := by
    simpa only [conj_conj] using continuous_conj.tendsto (conj x)
  filter_upwards [hc.eventually (analyticAt_iff_eventually_differentiableAt.mp hf)] with z hz
  simpa only [conj_conj] using hz.conj_conj

 theorem real_analytic_germ_conj {f : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ t : ℝ in 𝓝 x, conj (f t)=f t) :
    f =ᶠ[𝓝 (x : ℂ)] conj ∘ f ∘ conj := by
  have hfc : AnalyticAt ℂ (conj ∘ f ∘ conj) (x : ℂ) := by
    simpa only [conj_ofReal] using analyticAt_conj_conj hf
  apply (hf.frequently_eq_iff_eventually_eq hfc).mp
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ x at ht
    change (t : ℂ) ≠ (x : ℂ)
    exact_mod_cast ht
  apply ht.frequently
  have he : ∀ᶠ t : ℝ in 𝓝[≠] x, f t=(conj ∘ f ∘ conj) t := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with t ht
    simpa only [Function.comp_def,conj_ofReal] using ht.symm
  exact he.frequently

noncomputable def upperReflection (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else conj (f (conj z))

 theorem upperReflection_analyticAt_real {f F : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F x)
    (hg : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 ≤ z.im → f z=F z)
    (hr : ∀ᶠ t : ℝ in 𝓝 x, conj (f t)=f t) :
    AnalyticAt ℂ (upperReflection f) (x : ℂ) := by
  have hFr : ∀ᶠ t : ℝ in 𝓝 x, conj (F t)=F t := by
    filter_upwards [hr,(continuous_ofReal.tendsto x).eventually hg] with t ht hg'
    rw [← hg' (by simp)]
    exact ht
  have hFc := real_analytic_germ_conj hF hFr
  have hct : Tendsto conj (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa only [conj_ofReal] using continuous_conj.tendsto (x : ℂ)
  apply hF.congr
  filter_upwards [hg,hFc,hct.eventually hg] with z hz he hc
  dsimp [upperReflection]
  split_ifs with hup
  · exact (hz hup).symm
  · have hcup : 0 ≤ (conj z).im := by simp only [conj_im]; linarith
    rw [hc hcup]
    exact he

#print axioms upperReflection_analyticAt_real
end CatalanCore.Uniform.Root.G239.Curve
