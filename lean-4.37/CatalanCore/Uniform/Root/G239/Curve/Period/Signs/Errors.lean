module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PathSheets

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem highPathDeriv_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖highPathDeriv s‖ ≤ 18 := by
  have hre : (highPathDeriv s).re = 10-8*s := by simp [highPathDeriv]; ring
  have him : (highPathDeriv s).im = 8-16*s := by simp [highPathDeriv]; ring
  have hr : |(highPathDeriv s).re| ≤ 10 := by
    rw [hre]
    apply abs_le.mpr
    constructor <;> linarith [hs.1,hs.2]
  have hi : |(highPathDeriv s).im| ≤ 8 := by
    rw [him]
    apply abs_le.mpr
    constructor <;> linarith [hs.1,hs.2]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

noncomputable def approximateIntegrand (u v : ℝ → ℂ) (s : ℝ) : ℂ :=
  highPathDeriv s*(u s-v s)

theorem norm_integral_error_unit {f g : ℝ → ℂ} {ε : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s-g s‖ ≤ ε) :
    ‖(∫ s in (0 : ℝ)..1, f s)-(∫ s in (0 : ℝ)..1, g s)‖ ≤ ε := by
  rw [← intervalIntegral.integral_sub hf hg]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (fun s hs => he s (by
      have hh := uIoc_subset_uIcc hs
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hh))
  simpa using hh

/-- The complete period error is at most36 times the uniform error of either sheet. -/
theorem period_error_of_sheets {P : Parameters} (S : PreparedCurve P)
    (ha : (-3 : ℝ) ∈ S.ends.interval 1) (hb : (3 : ℝ) ∈ S.ends.interval 7)
    (u v : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hi : IntervalIntegrable (approximateIntegrand u v) volume 0 1)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ‖S.y 0 (highPath s)-u s‖ ≤ r)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ‖S.y 2 (highPath s)-v s‖ ≤ r) :
    |S.period+(∫ s in (0 : ℝ)..1, approximateIntegrand u v s).re| ≤ 36*r := by
  have hbnd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖rawHighIntegrand S s-approximateIntegrand u v s‖ ≤ 36*r := by
    have he : rawHighIntegrand S s-approximateIntegrand u v s =
        highPathDeriv s*((S.y 0 (highPath s)-u s)-(S.y 2 (highPath s)-v s)) := by
      unfold rawHighIntegrand approximateIntegrand
      ring
    rw [he,norm_mul]
    have hd := (norm_sub_le (S.y 0 (highPath s)-u s) (S.y 2 (highPath s)-v s)).trans
      (add_le_add (hu s hs) (hv s hs))
    calc
      _ ≤ 18*(r+r) := mul_le_mul (highPathDeriv_bound hs) hd (norm_nonneg _) (by norm_num)
      _ = 36*r := by ring
  have hn := norm_integral_error_unit (rawHighIntegrand_integrable S ha hb) hi hbnd
  have hre := (Complex.abs_re_le_norm
    ((∫ s in (0 : ℝ)..1, rawHighIntegrand S s)-(∫ s in (0 : ℝ)..1, approximateIntegrand u v s))).trans hn
  rw [Complex.sub_re] at hre
  have he : S.period+(∫ s in (0 : ℝ)..1, approximateIntegrand u v s).re =
      -((∫ s in (0 : ℝ)..1, rawHighIntegrand S s).re-
        (∫ s in (0 : ℝ)..1, approximateIntegrand u v s).re) := by
    rw [period_eq_high_path S ha hb]
    ring
  rw [he,abs_neg]
  exact hre

#print axioms period_error_of_sheets
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
