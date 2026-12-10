module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.AnalyticGauge
public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

/-- Symmetric and spectator phases become analytic after the single reciprocal-root correction is removed. -/
theorem curve_analytic_gauges {P : Parameters} (C : Curve P) (B : ℂ → ℂ)
    (hBc : ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1))
    (hBd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt B (1 / Beta.sq z) z) :
    ∃ E₀ E₁ E₃ : ℂ → ℂ, AnalyticAt ℂ E₀ (-1) ∧ AnalyticAt ℂ E₁ (-1) ∧ AnalyticAt ℂ E₃ (-1) ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im →
        E₀ z = C.g 0 z + C.g 2 z - (P.g0 / P.n0 : ℝ) * B z ∧
        E₁ z = C.g 1 z + (P.g0 / P.n0 : ℝ) * B z ∧ E₃ z = C.g 3 z := by
  obtain ⟨a, b, ha, hb, hb0, hmeet⟩ := C.end_neg_one.1
  obtain ⟨a₁, ha₁, hy₁⟩ := C.end_neg_one.2.1
  obtain ⟨a₃, ha₃, hy₃⟩ := C.end_neg_one.2.2
  simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] at ha hb hb0 hmeet ha₁ hy₁ ha₃ hy₃
  have hm' : ∀ᶠ z in 𝓝 (-1 : ℂ), z ≠ -1 → 0 ≤ z.im →
      C.y 0 z = a z + b z * (z + 1) ^ (-1 / 2 : ℂ) ∧
      C.y 2 z = a z - b z * (z + 1) ^ (-1 / 2 : ℂ) := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hmeet
  have hy₁' : ∀ᶠ z in 𝓝 (-1 : ℂ), z ≠ -1 → 0 ≤ z.im → C.y 1 z = a₁ z := by
    simpa [eventually_nhdsWithin_iff] using hy₁
  have hy₃' : ∀ᶠ z in 𝓝 (-1 : ℂ), z ≠ -1 → 0 ≤ z.im → C.y 3 z = a₃ z := by
    simpa [eventually_nhdsWithin_iff] using hy₃
  let R : ℂ → ℂ := fun z => -((P.h0 / P.n0 : ℝ) : ℂ) / (z - 1) +
    (((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) : ℂ) / z
  let R₃ : ℂ → ℂ := fun z => ((P.b0 / P.n0 : ℝ) : ℂ) / z + ((P.q0 / P.n0 : ℝ) : ℂ) / (z - 1)
  have hR : AnalyticAt ℂ R (-1) := by dsimp [R]; fun_prop (disch := norm_num)
  have hR₃ : AnalyticAt ℂ R₃ (-1) := by dsimp [R₃]; fun_prop (disch := norm_num)
  let φ₀ : ℂ → ℂ := fun z => C.g 0 z + C.g 2 z - (P.g0 / P.n0 : ℝ) * B z
  let φ₁ : ℂ → ℂ := fun z => C.g 1 z + (P.g0 / P.n0 : ℝ) * B z
  have hcscale : ContinuousWithinAt (fun z : ℂ => ((P.g0 / P.n0 : ℝ) : ℂ) * B z)
      {z : ℂ | 0 ≤ z.im} (-1) := continuousWithinAt_const.mul hBc
  have hc₀ : ContinuousWithinAt φ₀ {z : ℂ | 0 ≤ z.im} (-1) := by
    simpa only [Pi.add_def, Pi.sub_def] using
      ((C.g_cont 0 (-1) (by simp)).add (C.g_cont 2 (-1) (by simp))).sub hcscale
  have hc₁ : ContinuousWithinAt φ₁ {z : ℂ | 0 ≤ z.im} (-1) := by
    simpa only [Pi.add_def] using (C.g_cont 1 (-1) (by simp)).add hcscale
  have hd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im →
      HasDerivAt φ₀ (2 * a z + R z) z ∧ HasDerivAt φ₁ (a₁ z + R z) z ∧
      HasDerivAt (C.g 3) (a₃ z + R₃ z) z := by
    filter_upwards [hm', hy₁', hy₃', hBd] with z hm hy1 hy3 hB
    intro him
    have hne : z ≠ -1 := by intro he; simpa [he] using him
    have hy := hm hne him.le
    have hsum : C.y 0 z + C.y 2 z = 2 * a z := by rw [hy.1, hy.2]; ring
    have h1 := hy1 hne him.le
    have h3 := hy3 hne him.le
    have hd0 := ((C.g_deriv 0 z him).add (C.g_deriv 2 z him)).sub ((hB him).const_mul ((P.g0 / P.n0 : ℝ) : ℂ))
    have hd1 := (C.g_deriv 1 z him).add ((hB him).const_mul ((P.g0 / P.n0 : ℝ) : ℂ))
    refine ⟨?_, ?_, ?_⟩
    · convert hd0 using 1 <;> simp [R, Pi.add_def, Pi.sub_def] <;> linear_combination -hsum
    · convert hd1 using 1 <;> simp [R, Pi.add_def, h1] <;> ring
    · simpa [R₃, h3] using C.g_deriv 3 z him
  have hRa : AnalyticAt ℂ (fun z => (2 : ℂ) * a z + R z) (-1) := by
    exact (analyticAt_const.fun_mul ha).fun_add hR
  obtain ⟨E₀, hE₀, _, he₀⟩ := analytic_germ_of_upper_derivative (e := (-1 : ℝ))
    (by simpa using hRa) (by simpa using hc₀)
    (by simpa using hd.mono (fun z hz him => (hz him).1))
  obtain ⟨E₁, hE₁, _, he₁⟩ := analytic_germ_of_upper_derivative (e := (-1 : ℝ))
    (by simpa using ha₁.add hR) (by simpa using hc₁)
    (by simpa using hd.mono (fun z hz him => (hz him).2.1))
  obtain ⟨E₃, hE₃, _, he₃⟩ := analytic_germ_of_upper_derivative (e := (-1 : ℝ))
    (by simpa using ha₃.add hR₃) (by simpa using C.g_cont 3 (-1) (by simp))
    (by simpa using hd.mono (fun z hz him => (hz him).2.2))
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hE₀ he₀ hE₁ he₁ hE₃ he₃
  refine ⟨E₀, E₁, E₃, hE₀, hE₁, hE₃, ?_⟩
  filter_upwards [he₀, he₁, he₃] with z h0 h1 h3
  intro him
  exact ⟨h0 him, h1 him, h3 him⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

