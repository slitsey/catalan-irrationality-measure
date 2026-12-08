module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter
open scoped Topology NNReal

/-- The local zero level of an analytic primitive is modeled by a complex power.
The exponent is one more than the differential order in the chosen uniformizer. -/
theorem analytic_level_power_chart_with_inverse_lipschitz {W : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hW : AnalyticAt ℂ W a) (hm : analyticOrderAt (deriv W) a = m) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ e a = 0 ∧
      (∀ᶠ z in 𝓝 a, W z - W a = (e z) ^ (m + 1)) ∧
        ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0 : ℂ), LipschitzOnWith K e.symm U := by
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hOrder : analyticOrderAt (W · - W a) a = n := by
    simpa only [n, hm, Nat.cast_add, Nat.cast_one] using
      hW.analyticOrderAt_deriv_add_one.symm
  have hWa : AnalyticAt ℂ (W · - W a) a := hW.sub analyticAt_const
  obtain ⟨g, hg, hga, hfactor⟩ := hWa.analyticOrderAt_eq_natCast.mp hOrder
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g a) hn
  have hcnz : c ≠ 0 := fun h ↦ hga (by simp [← hc, h, hn.ne'])
  let q : ℂ → ℂ := fun z ↦ g z / g a
  have hq : AnalyticAt ℂ q a := hg.div analyticAt_const hga
  have hqa : q a ∈ Complex.slitPlane := by
    simp [q, hga]
  let root : ℂ → ℂ := fun z ↦ c * Complex.exp (Complex.log (q z) / n)
  have hroot : AnalyticAt ℂ root a := by
    have hlog : AnalyticAt ℂ (fun z ↦ Complex.log (q z)) a :=
      hq.clog hqa
    exact analyticAt_const.mul ((hlog.div analyticAt_const hnC).cexp)
  have hra : root a ≠ 0 := mul_ne_zero hcnz (Complex.exp_ne_zero _)
  have hrootPow : ∀ᶠ z in 𝓝 a, root z ^ n = g z := by
    filter_upwards [hq.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hqa)]
      with z hz
    have hlog : (n : ℂ) * (Complex.log (q z) / n) = Complex.log (q z) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hnC]
    dsimp only [root]
    rw [mul_pow, hc, ← Complex.exp_natCast_mul, hlog,
      Complex.exp_log (Complex.slitPlane_ne_zero hz)]
    dsimp only [q]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hga]
  let coordinate : ℂ → ℂ := fun z ↦ (z - a) * root z
  have hCoordinate : AnalyticAt ℂ coordinate a :=
    (analyticAt_id.sub analyticAt_const).mul hroot
  have hDerivative : HasDerivAt coordinate (root a) a := by
    simpa [coordinate] using
      ((hasDerivAt_id' a).sub_const a).fun_mul hroot.differentiableAt.hasDerivAt
  have hNonzeroDerivative : deriv coordinate a ≠ 0 := by
    simpa only [hDerivative.deriv] using hra
  let strictDerivative := hCoordinate.hasStrictDerivAt.hasStrictFDerivAt_equiv hNonzeroDerivative
  let e := strictDerivative.toOpenPartialHomeomorph coordinate
  have he : (e : ℂ → ℂ) = coordinate := strictDerivative.toOpenPartialHomeomorph_coe
  have inverse : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0 : ℂ), LipschitzOnWith K e.symm U := by
    have localInverse := strictDerivative.to_localInverse
    rw [show coordinate a = (0 : ℂ) by simp [coordinate]] at localInverse
    exact localInverse.exists_lipschitzOnWith
  refine ⟨e, strictDerivative.mem_toOpenPartialHomeomorph_source, by simp [he, coordinate], ?_, inverse⟩
  rw [he]
  filter_upwards [hfactor, hrootPow] with z hz hp
  change W z - W a = ((z - a) * root z) ^ n
  rw [mul_pow, hp]
  simpa only [smul_eq_mul] using hz

/-- The exact level model in its normalized complex coordinate. -/
theorem analytic_level_power_chart {W : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hW : AnalyticAt ℂ W a) (hm : analyticOrderAt (deriv W) a = m) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ e a = 0 ∧
      ∀ᶠ z in 𝓝 a, W z - W a = (e z) ^ (m + 1) := by
  obtain ⟨e, source, centre, model, _⟩ :=
    analytic_level_power_chart_with_inverse_lipschitz hW hm
  exact ⟨e, source, centre, model⟩

/-- In the normalized power coordinate the sign on a positive radius is the
sign of the corresponding angular cosine. -/
theorem polar_power_re (r θ : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n).re =
      r ^ n * Real.cos (n * θ) := by
  have hArg : (n : ℂ) * ((θ : ℂ) * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [mul_pow, ← Complex.exp_natCast_mul, hArg, ← Complex.ofReal_pow]
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem polar_power_zero_iff {r θ : ℝ} (hr : 0 < r) (n : ℕ) :
    (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n).re = 0 ↔
      ∃ k : ℤ, n * θ = (2 * k + 1) * Real.pi / 2 := by
  rw [polar_power_re, mul_eq_zero, or_iff_right (pow_pos hr n).ne', Real.cos_eq_zero_iff]

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.analytic_level_power_chart
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.polar_power_zero_iff

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.analytic_level_power_chart_with_inverse_lipschitz
