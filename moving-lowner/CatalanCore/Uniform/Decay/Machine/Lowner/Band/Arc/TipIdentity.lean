module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Clocked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology
 theorem ClockedLeg.complex_level_tip {ξ η T : ℝ} {W : ℂ → ℂ} {endpoint : ℂ} {b : Bool}
    (C : ClockedLeg ξ η W T endpoint b) (hW : AnalyticAt ℂ W I) :
    (fun ζ => W (C.clocked.v ζ)) =ᶠ[𝓝 (0:ℂ)]
      (fun ζ => (T:ℂ)*I*ζ^3*tipFactor b ζ) := by
  have hv : AnalyticAt ℂ C.clocked.v 0 :=
    C.clocked.v_hol.analyticAt (C.leg.isOpen_W.mem_nhds (C.leg.Icc_subset 0 (by norm_num)))
  have hcomp : AnalyticAt ℂ (fun ζ => W (C.clocked.v ζ)) 0 := by
    have hh : AnalyticAt ℂ W (C.clocked.v 0) := by rw [C.lift_tip]; exact hW
    exact AnalyticAt.comp (f := C.clocked.v) hh hv
  have hp : AnalyticAt ℂ (fun ζ : ℂ => (T:ℂ)*I*ζ^3*tipFactor b ζ) 0 :=
    (analyticAt_const.fun_mul (analyticAt_id.fun_pow 3)).fun_mul (tipFactor_analytic b)
  have he : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      W (C.clocked.v (σ:ℂ))=(T:ℂ)*I*(σ:ℂ)^3*tipFactor b (σ:ℂ) := by
    have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hs,self_mem_nhdsWithin] with σ hσ1 hσ0
    rw [C.clocked.level σ ⟨hσ0,hσ1⟩,C.clock_eq]
    simp only [clock,Complex.ofReal_mul,←shapeC_real,shapeC_tip]
    ring
  have hh := Arc.analytic_eq_of_real_right (x := 0)
    (by simpa only [Complex.ofReal_zero] using hcomp)
    (by simpa only [Complex.ofReal_zero] using hp) he
  simpa only [Complex.ofReal_zero] using hh
#print axioms ClockedLeg.complex_level_tip
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
