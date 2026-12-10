module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LogEndpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Cauchy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

def realClamp (a b x : ℝ) : ℝ := max a (min b x)

theorem realClamp_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : realClamp a b x ∈ Icc a b := by
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem realClamp_dist {a b s x : ℝ} (hab : a ≤ b) (hs : s ∈ Icc a b) :
    |s - realClamp a b x| ≤ |s - x| := by
  have hsa := hs.1
  have hsb := hs.2
  by_cases hx : x < a
  · have hxb : x ≤ b := hx.le.trans hab
    rw [realClamp, min_eq_right hxb, max_eq_left hx.le,
      abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (by linarith : 0 ≤ s - x)]
    linarith
  · have hax : a ≤ x := le_of_not_gt hx
    by_cases hxb : b < x
    · rw [realClamp, min_eq_left hxb.le, max_eq_right hab,
        abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (by linarith : s - x ≤ 0)]
      linarith
    · rw [realClamp, min_eq_right (le_of_not_gt hxb), max_eq_right hax]

theorem realClamp_complex_dist {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc a b) (z : ℂ) :
    |s - realClamp a b z.re| ≤ ‖(s : ℂ) - z‖ := by
  apply (realClamp_dist hab hs).trans
  simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((s : ℂ) - z)

theorem norm_cauchy_remainder_le {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    {L : NNReal} (hf : LipschitzOnWith L f (Icc a b)) {z : ℂ} (hz : z.im ≠ 0)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖(f s - f (realClamp a b z.re)) * ((s : ℂ) - z)⁻¹‖ ≤ L := by
  have hh := hf.dist_le_mul s hs (realClamp a b z.re) (realClamp_mem hab z.re)
  rw [dist_eq_norm, Real.dist_eq] at hh
  have hb : ‖f s - f (realClamp a b z.re)‖ ≤ (L : ℝ) * ‖(s : ℂ) - z‖ :=
    hh.trans (mul_le_mul_of_nonneg_left (realClamp_complex_dist hab hs z) L.coe_nonneg)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  exact (div_le_iff₀ (norm_pos_iff.mpr (real_sub_ne_zero hz s))).mpr hb

theorem norm_cauchy_endpoint_log_le {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b)
    {L : NNReal} (hf : LipschitzOnWith L f (Icc a b)) (hc : c ∈ Icc a b) (hfc : f c = 0)
    (z : ℂ) : ‖f (realClamp a b z.re) * Complex.log ((c : ℂ) - z)‖ ≤
      (L : ℝ) * (|‖(c : ℂ) - z‖ * Real.log ‖(c : ℂ) - z‖| + ‖(c : ℂ) - z‖ * Real.pi) := by
  have hh := hf.dist_le_mul c hc (realClamp a b z.re) (realClamp_mem hab z.re)
  rw [hfc, dist_zero_left, Real.dist_eq] at hh
  have hb : ‖f (realClamp a b z.re)‖ ≤ (L : ℝ) * ‖(c : ℂ) - z‖ :=
    hh.trans (mul_le_mul_of_nonneg_left (realClamp_complex_dist hab hc z) L.coe_nonneg)
  calc
    _ = ‖f (realClamp a b z.re)‖ * ‖Complex.log ((c : ℂ) - z)‖ := norm_mul _ _
    _ ≤ ((L : ℝ) * ‖(c : ℂ) - z‖) * ‖Complex.log ((c : ℂ) - z)‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = (L : ℝ) * ‖((c : ℂ) - z) * Complex.log ((c : ℂ) - z)‖ := by rw [norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_mul_log_le _) L.coe_nonneg

#print axioms norm_cauchy_remainder_le
#print axioms norm_cauchy_endpoint_log_le

end CatalanCore.Uniform.Decay.Machine.RH.Beta
