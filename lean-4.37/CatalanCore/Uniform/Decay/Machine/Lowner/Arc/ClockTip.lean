module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLift
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology
namespace FiniteEnd.AnalyticLift
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc I E e} {F : FiniteEnd A} (L : F.AnalyticLift)

 theorem tip_derivative_ne_zero (hW : AnalyticAt ℂ W I) (hord : analyticOrderAt W I=3) :
    deriv L.map 0 ≠ 0 := by
  obtain ⟨g,hga,hg0,hgd,heq⟩ := cubic_clock_chart F.positive hW hord F.inner_continuous F.inner_tip
    (fun σ hσ => F.inner_level hσ)
  have hreal : ∀ᶠ σ : ℝ in 𝓝[>] 0, L.map (σ:ℂ)=g (σ:ℂ) := by
    have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [heq,self_mem_nhdsWithin,hs] with σ he h0 h1
    rw [L.interior_eq ⟨h0,h1⟩]
    exact he
  have hh := analytic_eq_of_real_right (L.analytic 0 (L.contains 0 (by norm_num))) hga hreal
  simp only [Complex.ofReal_zero] at hh
  rw [hh.deriv_eq]
  exact hgd

 theorem complex_level_tip (hW : AnalyticAt ℂ W I) :
    (fun ζ => W (L.map ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => I*(F.bound:ℂ)*ζ^3) := by
  have hv := L.analytic 0 (L.contains 0 (by norm_num))
  have hcomp : AnalyticAt ℂ (fun ζ => W (L.map ζ)) 0 := by
    have hWa : AnalyticAt ℂ W (L.map 0) := by rw [L.tip]; exact hW
    simpa only [Function.comp_def] using AnalyticAt.comp (f := L.map) hWa hv
  have hp : AnalyticAt ℂ (fun ζ : ℂ => I*(F.bound:ℂ)*ζ^3) 0 := by fun_prop
  have hreal : ∀ᶠ σ : ℝ in 𝓝[>] 0, W (L.map (σ:ℂ))=I*(F.bound:ℂ)*(σ:ℂ)^3 := by
    have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [self_mem_nhdsWithin,hs] with σ h0 h1
    rw [L.level ⟨h0,h1⟩]
    simp only [FiniteEnd.time,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have hh := analytic_eq_of_real_right hcomp hp hreal
  simpa only [Complex.ofReal_zero] using hh
end FiniteEnd.AnalyticLift
#print axioms FiniteEnd.AnalyticLift.tip_derivative_ne_zero
#print axioms FiniteEnd.AnalyticLift.complex_level_tip
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

