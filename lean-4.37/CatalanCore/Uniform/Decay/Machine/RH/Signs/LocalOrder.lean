module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology

/-- Integrating an analytic differential of order m gives a primitive increment of order m+1. -/
theorem analytic_primitive_factor {G B : ℂ → ℂ} {m : ℕ}
    (hG : AnalyticAt ℂ G 0) (hB : AnalyticAt ℂ B 0) (hB0 : B 0 ≠ 0)
    (hder : deriv G =ᶠ[𝓝 0] fun z => z ^ m * B z) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, G z - G 0 = z ^ (m + 1) * A z := by
  have hF : AnalyticAt ℂ (fun z : ℂ => z ^ m * B z) 0 :=
    (analyticAt_id.pow m).mul hB
  have hD : analyticOrderAt (deriv G) 0 = m := by
    rw [analyticOrderAt_congr hder]
    apply hF.analyticOrderAt_eq_natCast.mpr
    refine ⟨B, hB, hB0, ?_⟩
    filter_upwards [] with z
    simp only [sub_zero, smul_eq_mul]
  have hOrder : analyticOrderAt (fun z => G z - G 0) 0 = m + 1 := by
    simpa only [hD, Nat.cast_add, Nat.cast_one] using hG.analyticOrderAt_deriv_add_one.symm
  obtain ⟨A, hA, hA0, heq⟩ := (hG.sub analyticAt_const).analyticOrderAt_eq_natCast.mp hOrder
  exact ⟨A, hA, hA0, by simpa only [sub_zero, smul_eq_mul, Pi.sub_apply] using heq⟩

end CatalanCore.Uniform.Decay.Machine.RH

