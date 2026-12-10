module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIdentity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- The real cubic clock determines its full complex analytic germ at the tip. -/
theorem ClockedLift.complex_cubic_clock {L : AnalyticLeg} {ξ η T : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) (hv0 : C.v 0 = I) (hW : DifferentiableOn ℂ W upper)
    (hclock : ∀ t : ℝ, C.clock t = T*t^3) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), W (C.v ζ) = ((T : ℂ)*I)*ζ^3 := by
  have h0W : (0 : ℂ) ∈ L.W := by simpa using L.Icc_subset 0 (by norm_num)
  have hc := (C.v_hol.differentiableAt (L.isOpen_W.mem_nhds h0W)).continuousAt
  have hu : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.v ζ ∈ upper :=
    hc.preimage_mem_nhds (upper_open.mem_nhds (by simp [hv0,upper]))
  have hdom : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ L.W := L.isOpen_W.mem_nhds h0W
  obtain ⟨r,hr,hgood⟩ := Metric.mem_nhds_iff.mp (hdom.and hu)
  let V := ball (0 : ℂ) r
  have hsub : V ⊆ L.W := fun ζ hζ => (hgood hζ).1
  have hf : AnalyticOnNhd ℂ (fun ζ => W (C.v ζ)) V :=
    (hW.analyticOnNhd upper_open).comp ((C.v_hol.analyticOnNhd L.isOpen_W).mono hsub) (fun ζ hζ => (hgood hζ).2)
  have hg : AnalyticOnNhd ℂ (fun ζ : ℂ => ((T : ℂ)*I)*ζ^3) V := by fun_prop
  let t := min (r/2) (1/2 : ℝ)
  have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htV : (t : ℂ) ∈ V := by simpa [V,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0] using htr
  have heq := analytic_eq_on_real_interval isOpen_ball (convex_ball _ _).isPreconnected hf hg ⟨ht0,ht1⟩ htV (by
    intro s hs hsV
    rw [C.level s hs,hclock s]
    push_cast
    ring)
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ζ hζ
  exact heq hζ

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ClockedLift.complex_cubic_clock
