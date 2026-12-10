module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RawTransport

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def highPath (s : ℝ) : ℂ := -3+6*(s : ℂ)+(4+8*Complex.I)*((s : ℂ)*(1-s))
noncomputable def highPathDeriv (s : ℝ) : ℂ := 6+(4+8*Complex.I)*(1-2*(s : ℂ))

theorem highPath_continuous : Continuous highPath := by unfold highPath; fun_prop
@[simp] theorem highPath_zero : highPath 0 = -3 := by simp [highPath]
@[simp] theorem highPath_one : highPath 1 = 3 := by norm_num [highPath]
@[simp] theorem highPath_re (s : ℝ) : (highPath s).re = -3+6*s+4*s*(1-s) := by simp [highPath]; ring
@[simp] theorem highPath_im (s : ℝ) : (highPath s).im = 8*s*(1-s) := by simp [highPath]; ring

theorem highPath_deriv (s : ℝ) : HasDerivAt highPath (highPathDeriv s) s := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hh := ((hasDerivAt_const s (-3 : ℂ)).add (hc.const_mul 6)).add
    ((hc.mul ((hasDerivAt_const s (1 : ℂ)).sub hc)).const_mul (4+8*Complex.I))
  unfold highPath highPathDeriv
  convert hh using 1 <;> simp only [Pi.add_def,Pi.sub_def,Pi.mul_def] <;>
    first | (funext v; ring) | ring

theorem highPath_upper {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ (highPath s).im := by
  rw [highPath_im]; exact mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2)
theorem highPath_strict {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < (highPath s).im := by
  rw [highPath_im]; exact mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)

/-- The whole path stays away from the two logarithmic poles. -/
theorem highPath_pole_distance {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1/2 < ‖highPath s‖ ∧ 1/2 < ‖highPath s-1‖ := by
  have him := highPath_upper hs
  have hsn : 0 ≤ s*(1-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hre := Complex.abs_re_le_norm (highPath s)
  have hi := Complex.abs_im_le_norm (highPath s)
  have hre1 := Complex.abs_re_le_norm (highPath s-1)
  have hi1 := Complex.abs_im_le_norm (highPath s-1)
  simp only [highPath_re,highPath_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero] at hre hi hre1 hi1
  constructor
  · by_contra hn
    have h := le_of_not_gt hn
    have hh := abs_le.mp (hre.trans h)
    have hv := (le_abs_self _).trans (hi.trans h)
    have hsl : (3 : ℝ)/8 ≤ s := by nlinarith
    have hsu : s ≤ (7 : ℝ)/12 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hsl) (sub_nonneg.mpr hsu)]
  · by_contra hn
    have h := le_of_not_gt hn
    have hh := abs_le.mp (hre1.trans h)
    have hv := (le_abs_self _).trans (hi1.trans h)
    have hsl : (13 : ℝ)/24 ≤ s := by nlinarith
    have hsu : s ≤ (3 : ℝ)/4 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hsl) (sub_nonneg.mpr hsu)]

#print axioms highPath_pole_distance
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
