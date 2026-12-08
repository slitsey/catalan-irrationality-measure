module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.PrimitiveExtension
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem extend_primitive_quarter {W F : ℂ → ℂ}
    (hW : ∀ᶠ u in 𝓝[quarter] (0 : ℂ), DifferentiableAt ℂ W u) (hF : AnalyticAt ℂ F 0)
    (he : ∀ᶠ u in 𝓝[quarter] (0 : ℂ), deriv W u = F u) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V =ᶠ[𝓝[quarter] (0 : ℂ)] W ∧
      deriv V =ᶠ[𝓝 (0 : ℂ)] F := by
  have hloc := hF.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp (hW.and he))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hd : DifferentiableOn ℂ F (ball (0 : ℂ) r) :=
    fun u hu => ((hball (mem_ball.mp hu)).1.differentiableAt).differentiableWithinAt
  obtain ⟨L,hL⟩ := hd.isExactOn_ball
  let S : Set ℂ := ball (0 : ℂ) r ∩ quarter
  have hsub : ∀ u ∈ S, HasDerivAt (fun v => W v-L v) 0 u := by
    intro u hu
    have hh := ((hball (mem_ball.mp hu.1)).2 hu.2).1.hasDerivAt.sub (hL u hu.1)
    simpa only [((hball (mem_ball.mp hu.1)).2 hu.2).2,sub_self,Pi.sub_def] using hh
  obtain ⟨c,hc⟩ := (isOpen_ball.inter quarter_open).exists_is_const_of_deriv_eq_zero
    ((convex_ball _ _).inter quarter_convex).isPreconnected
    (fun u hu => (hsub u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hsub u hu).deriv)
  have hLd : DifferentiableOn ℂ L (ball (0 : ℂ) r) :=
    fun u hu => (hL u hu).differentiableAt.differentiableWithinAt
  have hb : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds (mem_ball_self hr)
  refine ⟨fun u => L u+c,(hLd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))).add analyticAt_const,?_,?_⟩
  · filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hub huq
    have hh := hc u ⟨hub,huq⟩
    linear_combination -hh
  · filter_upwards [hb] with u hu
    exact ((hL u hu).add_const c).deriv

theorem cubic_order_of_phase {V K : ℂ → ℂ} (hV : AnalyticAt ℂ V 0)
    (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hKd : deriv K 0 ≠ 0)
    (hd : deriv V =ᶠ[𝓝 (0 : ℂ)] (fun u => 2*u*K u)) :
    analyticOrderAt (fun u => V u-V 0) 0 = 3 := by
  have hKo := hK.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hK0 hKd
  have hlin : AnalyticAt ℂ (fun u : ℂ => 2*u) 0 := analyticAt_const.mul analyticAt_id
  have hlo : analyticOrderAt (fun u : ℂ => 2*u) 0 = 1 := by
    apply hlin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp
    · have hh := ((hasDerivAt_id (0 : ℂ)).const_mul 2).deriv
      simp only [id_eq,mul_one] at hh
      rw [hh]
      norm_num
  have hdo : analyticOrderAt (deriv V) 0 = 2 := by
    rw [analyticOrderAt_congr hd,analyticOrderAt_fun_mul hlin hK,hlo,hKo]
    norm_num
  have hh := hV.analyticOrderAt_deriv_add_one
  rw [hdo] at hh
  convert hh.symm using 1 <;> norm_num

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
