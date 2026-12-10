module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.QuarterPath
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.PowerClockGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClosedGerms
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux

noncomputable def endMap (d : Data) (j : ℝ) (u : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  Band.quarterLift d j (u (1-ζ))

 theorem endMap_analytic (d : Data) (h : d.Admissible) (j : ℝ) {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0=0) : AnalyticAt ℂ (endMap d j u) 1 := by
  have ha : AnalyticAt ℂ (fun ζ : ℂ => (1:ℂ)-ζ) (1:ℂ) := by fun_prop
  have hinner : AnalyticAt ℂ (fun ζ : ℂ => u ((1:ℂ)-ζ)) (1:ℂ) := by
    have hh : AnalyticAt ℂ u ((1:ℂ)-(1:ℂ)) := by simpa only [sub_self] using hu
    simpa only [Function.comp_def] using AnalyticAt.comp (f := fun ζ : ℂ => (1:ℂ)-ζ) hh ha
  have hout : AnalyticAt ℂ (Band.quarterLift d j) (u ((1:ℂ)-(1:ℂ))) := by
    rw [sub_self,hu0]
    exact Band.quarterLift_analytic d h j
  rw [show endMap d j u=(fun ζ : ℂ => Band.quarterLift d j (u ((1:ℂ)-ζ))) from by funext ζ; rfl]
  exact AnalyticAt.comp (f := fun ζ : ℂ => u ((1:ℂ)-ζ)) hout hinner
 theorem endMap_one (d : Data) (h : d.Admissible) (j : ℝ) {u : ℂ → ℂ} (hu0 : u 0=0) :
    endMap d j u 1=(j:ℂ) := by simp only [endMap,sub_self,hu0,Band.quarterLift_zero d h j]

namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)

 theorem end_chart (d : Data) (h : d.Admissible) (b : Bool) {V : ℂ → ℂ}
    (hV : AnalyticAt ℂ V 0) (hV0 : V 0=(F.bound:ℂ)*I)
    (hVe : V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)))
    (hord : analyticOrderAt (fun u => V u-V 0) 0=endOrder b) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=0 ∧ deriv u 0 ≠ 0 ∧
      F.lift b =ᶠ[𝓝[Icc (0:ℝ) 1] 1] (fun σ => endMap d F.point u (σ:ℂ)) := by
  let H : ℂ → ℂ := fun ζ => -(F.bound:ℂ)*I*endFactor b (1-ζ)
  have hH : AnalyticAt ℂ H 0 := by
    apply analyticAt_const.fun_mul
    simpa only [Function.comp_def] using AnalyticAt.comp (f := fun ζ : ℂ => (1:ℂ)-ζ)
      (show AnalyticAt ℂ (endFactor b) (1-0) by simpa only [sub_zero] using endFactor_analytic b)
      (analyticAt_const.fun_sub analyticAt_id)
  have hH0 : H 0 ≠ 0 := by
    dsimp only [H]
    rw [sub_zero]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr F.positive.ne')) I_ne_zero) (endFactor_one_ne b)
  have hq := F.quarterPath_limit d h b
  have hinner := (F.inner_end b).comp reverse_tip
  have hm : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      V (F.quarterPath d b τ)=W (F.inner b (1-τ)) := by
    have hleft := hinner.eventually (Band.quarterLift_coordinate_germ d h F.point_ne_zero)
    filter_upwards [hq.eventually hVe,hleft] with τ ht hlt
    rw [ht]
    dsimp only [quarterPath]
    simpa only [Function.comp_def,id_eq] using congrArg W hlt
  have hlev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      V (F.quarterPath d b τ)-V 0=(τ:ℂ)^(endOrder b)*H (τ:ℂ) := by
    have hsmall : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hm,hsmall,self_mem_nhdsWithin] with τ hτ hτ1 hτ0
    have hτpos : 0<τ := hτ0
    have hs : 1-τ ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
    rw [hτ,hV0,F.inner_level b hs]
    simp only [time,clock,Complex.ofReal_mul,←shapeC_real,Complex.ofReal_sub,Complex.ofReal_one]
    have hp := shapeC_end b (1-(τ:ℂ))
    rw [show (1:ℂ)-(1-(τ:ℂ))=(τ:ℂ) from by ring] at hp
    dsimp only [H]
    linear_combination -(F.bound:ℂ)*I*hp
  obtain ⟨u,hua,hu0,hud,hue⟩ := power_clock_chart_eventually (endOrder_ne_zero b)
    (hV.fun_sub analyticAt_const) hord hH hH0 (F.quarterPath_continuous d h b)
    (hq.mono_right nhdsWithin_le_nhds) hlev
  have he : F.lift b =ᶠ[𝓝[<] (1:ℝ)] (fun σ => endMap d F.point u (σ:ℂ)) := by
    have hleft := (F.inner_end b).eventually (Band.quarterLift_coordinate_germ d h F.point_ne_zero)
    have hs : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [reverse_end.eventually hue,hleft,hs,self_mem_nhdsWithin] with σ hσ hleftσ hσ0 hσ1
    simp only [id_eq] at hleftσ
    rw [F.lift_inner b ⟨hσ0,hσ1⟩,←hleftσ]
    have hqeq : Band.quarterCoordinate d F.point (F.inner b σ)=u ((1-σ:ℝ):ℂ) := by
      simpa only [quarterPath,show (1:ℝ)-(1-σ)=σ from by ring] using hσ
    rw [hqeq]
    simp only [endMap,Complex.ofReal_sub,Complex.ofReal_one]
  exact ⟨u,hua,hu0,hud,Arc.left_germ_Icc he (by rw [F.lift_one,Complex.ofReal_one,endMap_one d h F.point hu0])⟩
end FiniteEnd
#print axioms FiniteEnd.end_chart
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc


