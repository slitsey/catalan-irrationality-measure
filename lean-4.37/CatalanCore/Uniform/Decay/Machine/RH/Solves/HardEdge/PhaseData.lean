module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveCoordinate
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PrimitiveReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

/-- The coordinate, analytic root coefficient, and regular phase correction are chosen together. -/
theorem curve_phase_data_full {P : Parameters} (C : Curve P) :
    ∃ A B H f : ℂ → ℂ, AnalyticAt ℂ A (-1) ∧
      ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0 ∧
      AnalyticAt ℂ H (-1) ∧ (H (-1)).im = 0 ∧ 0 < (H (-1)).re ∧
      (∀ᶠ z in 𝓝 (-1 : ℂ), H (star z) = star (H z)) ∧
      AnalyticAt ℂ f (-1) ∧ f (-1) = 0 ∧ deriv f (-1) ≠ 0 ∧
      (∀ᶠ z in 𝓝 (-1 : ℂ), HasDerivAt A (regularCorrection P z) z) ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im →
        HasDerivAt B (1 / Beta.sq z) z ∧ 0 < (f z).im ∧
        4 * f z ^ (1 / 2 : ℂ) = (z + 1) ^ (1 / 2 : ℂ) * H z ∧
        (z + 1) ^ (1 / 2 : ℂ) * H z =
          C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z := by
  obtain ⟨A, B, hA, hAe, hBc, hB0, hAd, hd⟩ := corrected_curve_phase_with_derivative C
  obtain ⟨a, b, ha, hb, hbi, hbr, htrace, hmeet⟩ := curve_positive_meet C
  let φ : ℂ → ℂ := fun z => C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z
  have hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (-1) := by
    have hscale : ContinuousWithinAt (fun z : ℂ => ((P.g0 / P.n0 : ℝ) : ℂ) * B z)
        {z : ℂ | 0 ≤ z.im} (-1) := continuousWithinAt_const.mul hBc
    have h := (((C.g_cont 0 (-1) (by simp)).sub (C.g_cont 2 (-1) (by simp))).sub
      hscale).sub hA.continuousAt.continuousWithinAt
    simpa only [Pi.sub_def] using h
  have hφ0 : φ (-1) = 0 := by simp [φ, hB0, hAe]
  have hφd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt φ (C.y 0 z - C.y 2 z) z :=
    hd.mono fun z hz him => (hz him).2
  have hbc : b (-1) = (((b (-1)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using hbi)
  have he := endpoint_coordinate (e := (-1 : ℝ)) (c := (b (-1)).re)
    (by simpa using hb) hbr (by simpa using hbc) htrace
    (by simpa using hmeet) (by simpa using hφc) (by simpa using hφ0) (by simpa using hφd)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at he
  obtain ⟨f, hf, hf0, hdf, hcoord⟩ := he
  let H := primitiveCoefficient b (-1)
  have hH : AnalyticAt ℂ H (-1) := primitiveCoefficient_analyticAt hb
  have hH0 : H (-1) = 4 * b (-1) := primitiveCoefficient_center b (-1)
  have hb0 : b (-1) ≠ 0 := by intro he; simpa [he] using hbr
  have hbs : star (b (-1)) = b (-1) := by rw [hbc]; simp
  have htrace' : ∀ᶠ x : ℝ in 𝓝[<] (-1), star (b x) = b x := by
    filter_upwards [htrace] with x hx
    apply Complex.ext <;> simp [Complex.star_def, hx]
  have hreflect : ∀ᶠ z in 𝓝 (-1 : ℂ), H (star z) = star (H z) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, H] using
      primitive_reflection_of_real_trace (e := (-1 : ℝ)) (by simpa using hb)
        (by simpa using hb0) (by simpa using hbs) htrace'
  have hphase := phase_of_meet_witness (e := (-1 : ℝ)) (by simpa using hb)
    (by simpa using hmeet) (by simpa using hφc) (by simpa using hφ0) (by simpa using hφd)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] at hphase
  refine ⟨A, B, H, f, hA, hBc, hB0, hH, ?_, ?_, hreflect, hf, hf0, hdf, hAd, ?_⟩
  · rw [hH0]; simp [Complex.mul_im, hbi]
  · rw [hH0]; simpa [Complex.mul_re] using (mul_pos (by norm_num : (0 : ℝ) < 4) hbr)
  · filter_upwards [hd, hcoord, hphase] with z hdz hcz hpz
    intro him
    have hp : (z + 1) ^ (1 / 2 : ℂ) * H z = φ z := by
      simpa only [localPhase, H, sub_neg_eq_add] using (hpz him).symm
    exact ⟨(hdz him).1, (hcz him).1, (hcz him).2.trans hp.symm, hp⟩

theorem curve_phase_data_with_reflection {P : Parameters} (C : Curve P) :
    ∃ A B H f : ℂ → ℂ, AnalyticAt ℂ A (-1) ∧
      ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0 ∧
      AnalyticAt ℂ H (-1) ∧ (H (-1)).im = 0 ∧ 0 < (H (-1)).re ∧
      (∀ᶠ z in 𝓝 (-1 : ℂ), H (star z) = star (H z)) ∧
      AnalyticAt ℂ f (-1) ∧ f (-1) = 0 ∧ deriv f (-1) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im →
        HasDerivAt B (1 / Beta.sq z) z ∧ 0 < (f z).im ∧
        4 * f z ^ (1 / 2 : ℂ) = (z + 1) ^ (1 / 2 : ℂ) * H z ∧
        (z + 1) ^ (1 / 2 : ℂ) * H z =
          C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z := by
  obtain ⟨A, B, H, f, hA, hBc, hB0, hH, hHi, hHr, hreflect, hf, hf0, hdf, _, hupper⟩ :=
    curve_phase_data_full C
  exact ⟨A, B, H, f, hA, hBc, hB0, hH, hHi, hHr, hreflect, hf, hf0, hdf, hupper⟩

theorem curve_phase_data {P : Parameters} (C : Curve P) :
    ∃ A B H f : ℂ → ℂ, AnalyticAt ℂ A (-1) ∧
      ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0 ∧
      AnalyticAt ℂ H (-1) ∧ (H (-1)).im = 0 ∧ 0 < (H (-1)).re ∧
      AnalyticAt ℂ f (-1) ∧ f (-1) = 0 ∧ deriv f (-1) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im →
        HasDerivAt B (1 / Beta.sq z) z ∧ 0 < (f z).im ∧
        4 * f z ^ (1 / 2 : ℂ) = (z + 1) ^ (1 / 2 : ℂ) * H z ∧
        (z + 1) ^ (1 / 2 : ℂ) * H z =
          C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z := by
  obtain ⟨A, B, H, f, hA, hBc, hB0, hH, hHi, hHr, _, hf, hf0, hdf, hupper⟩ :=
    curve_phase_data_with_reflection C
  exact ⟨A, B, H, f, hA, hBc, hB0, hH, hHi, hHr, hf, hf0, hdf, hupper⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


