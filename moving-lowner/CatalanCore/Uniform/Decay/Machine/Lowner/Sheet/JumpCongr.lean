module

public import CatalanCore.Uniform.Decay.Machine.CauchyRep

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric

/-- A local equality near an arc point preserves its analytic jump germs. -/
theorem gJump_congr {L : AnalyticLeg} {h G H : ℂ → ℂ} {t : ℝ}
    (hj : GJump L h G t) (heq : H =ᶠ[𝓝 (L.γ (t : ℂ))] G) : GJump L h H t := by
  obtain ⟨V,hV,ht,hVW,hd,Gp,Gm,hGp,hGm,hp,hm,hjump⟩ := hj
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp heq
  let U := V ∩ L.γ ⁻¹' ball (L.γ (t : ℂ)) r
  have hU : IsOpen U := (L.continuousOn_γ.mono hVW).isOpen_inter_preimage hV isOpen_ball
  refine ⟨U,hU,⟨ht,mem_ball_self hr⟩,(fun τ hτ => hVW hτ.1),
    (fun τ hτ => hd τ hτ.1),Gp,Gm,hGp.mono (image_mono inter_subset_left),hGm.mono (image_mono inter_subset_left),?_,?_,?_⟩
  · intro τ hτ hi
    exact (hball hτ.2).trans (hp τ hτ.1 hi)
  · intro τ hτ hi
    exact (hball hτ.2).trans (hm τ hτ.1 hi)
  · intro τ hτ
    exact hjump τ hτ.1

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.gJump_congr
