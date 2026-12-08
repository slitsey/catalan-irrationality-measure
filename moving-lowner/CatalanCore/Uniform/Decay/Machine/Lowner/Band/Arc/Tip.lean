module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Basic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.PowerClockGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClosedGerms
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)

 theorem tip_chart (b : Bool) (hW : AnalyticAt ℂ W I) (hord : analyticOrderAt W I=3) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0=I ∧ deriv g 0 ≠ 0 ∧
      F.lift b =ᶠ[𝓝[Icc (0:ℝ) 1] 0] (fun σ => g (σ:ℂ)) := by
  let H : ℂ → ℂ := fun ζ => (F.bound:ℂ)*I*tipFactor b ζ
  have hH : AnalyticAt ℂ H 0 := analyticAt_const.fun_mul (tipFactor_analytic b)
  have hH0 : H 0 ≠ 0 := mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr F.positive.ne') I_ne_zero) (tipFactor_zero_ne b)
  have hlev : ∀ σ ∈ Ioo (0:ℝ) 1, W (F.inner b σ)=(σ:ℂ)^3*H (σ:ℂ) := by
    intro σ hσ
    rw [F.inner_level b hσ]
    simp only [time,clock,Complex.ofReal_mul,←shapeC_real,shapeC_tip]
    dsimp only [H]
    ring
  obtain ⟨g,hga,hg0,hgd,heq⟩ := power_clock_chart (by norm_num : (3:ℕ)≠0)
    hW hord hH hH0 (F.inner_continuous b) (F.inner_tip b) hlev
  have he : F.lift b =ᶠ[𝓝[>] (0:ℝ)] (fun σ => g (σ:ℂ)) := by
    have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [heq,self_mem_nhdsWithin,hs] with σ hσ h0 h1
    rw [F.lift_inner b ⟨h0,h1⟩]
    exact hσ
  exact ⟨g,hga,hg0,hgd,Arc.right_germ_Icc he (by rw [F.lift_zero]; exact hg0.symm)⟩
end FiniteEnd
#print axioms FiniteEnd.tip_chart
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
