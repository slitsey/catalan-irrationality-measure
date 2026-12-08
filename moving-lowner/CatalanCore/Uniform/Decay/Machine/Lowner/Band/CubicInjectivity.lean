module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CubicSector

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric

theorem cubic_injective_quarter {V : ℂ → ℂ} (hV : AnalyticAt ℂ V 0)
    (ho : analyticOrderAt (fun u => V u-V 0) 0 = 3) :
    ∃ r > 0, InjOn V (ball (0 : ℂ) r ∩ quarter) := by
  obtain ⟨φ,hφ,hφ0,hφd,hpow⟩ := Arc.cubic_analytic_coordinate (hV.sub analyticAt_const) ho
  obtain ⟨c,hc,hsector⟩ := analytic_quarter_sector hφ hφ0 hφd
  let q := hφ.hasStrictDerivAt.localInverse φ (deriv φ 0) 0 hφd
  have hleft : ∀ᶠ u in 𝓝 (0 : ℂ), q (φ u) = u :=
    hφ.hasStrictDerivAt.eventually_left_inverse hφd
  have hsec := eventually_nhdsWithin_iff.mp hsector
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hpow.and (hleft.and hsec))
  refine ⟨r,hr,?_⟩
  intro a ha b hb hab
  have hA := hball (mem_ball.mp ha.1)
  have hB := hball (mem_ball.mp hb.1)
  have hcube : (c*φ a)^3 = (c*φ b)^3 := by
    rw [mul_pow,mul_pow,← hA.1,← hB.1]
    simp only [Pi.sub_apply,hab]
  have he := cube_injective_sector (hA.2.2 ha.2) (hB.2.2 hb.2) hcube
  have hφeq := mul_left_cancel₀ hc he
  calc
    a = q (φ a) := hA.2.1.symm
    _ = q (φ b) := congrArg q hφeq
    _ = b := hB.2.1

#print axioms cubic_injective_quarter

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
