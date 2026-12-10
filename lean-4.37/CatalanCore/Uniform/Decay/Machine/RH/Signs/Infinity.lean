module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex Bornology
open CatalanMeasure.Parametric

namespace Beta

theorem norm_sq_le (z : ℂ) : ‖sq z‖ ≤ ‖z‖ + 1 := by
  have hs : ‖sq z‖ ^ 2 ≤ ‖z‖ ^ 2 + 1 := by
    rw [← norm_pow, sq_squared]
    exact (norm_sub_le _ _).trans (by simp)
  nlinarith [norm_nonneg (sq z), norm_nonneg z]

theorem log_norm_z₂_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    Real.log ‖z₂ z‖ ≤ Real.log 3 + Real.log ‖z‖ := by
  have hnorm : ‖z₂ z‖ ≤ 3 * ‖z‖ := by
    have htri := norm_add_le z (sq z)
    have hs := norm_sq_le z
    dsimp [z₂]
    linarith
  rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt (lt_of_lt_of_le zero_lt_one hz))]
  exact Real.log_le_log (norm_pos_iff.mpr (z₂_ne_zero z)) hnorm

end Beta

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The logarithmic drift of the lens is negative at infinity, uniformly in the closed upper half plane. -/
theorem lensPhase_eventually_lt (hP : Admissible P) (c : ℝ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}, C.lensPhase z < c := by
  let U : Filter ℂ := cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  have hg : (2 : ℝ) * P.g0 < P.n0 := by exact_mod_cast hP.2.2.2.2
  have ha : (0 : ℝ) ≤ P.g0 / P.n0 := div_nonneg (Nat.cast_nonneg _) hn.le
  have heps : 0 < 1 - 2 * (P.g0 / P.n0 : ℝ) := by
    apply sub_pos.mpr
    rw [← mul_div_assoc]
    exact (div_lt_one hn).mpr hg
  have h₁ : Tendsto (C.g 1) U (𝓝 (C.l 1 : ℂ)) := by simpa [U] using C.g_infty 1
  have h₀ : Tendsto (fun z => C.g 0 z - Complex.log z) U (𝓝 (C.l 0 : ℂ)) := by
    simpa [U] using C.g_infty 0
  have hid (z : ℂ) : (C.g 1 z - (C.g 0 z - Complex.log z)).re =
      (C.g 1 z - C.g 0 z).re + Real.log ‖z‖ := by
    simp only [Complex.sub_re, Complex.log_re]
    ring
  have hF : Tendsto (fun z => (C.g 1 z - C.g 0 z).re + Real.log ‖z‖) U (𝓝 (C.l 1 - C.l 0)) := by
    have ht := (Complex.continuous_re.tendsto (C.l 1 - C.l 0 : ℂ)).comp (h₁.sub h₀)
    have heq : (Complex.re ∘ fun z => C.g 1 z - (C.g 0 z - Complex.log z)) =
        (fun z => (C.g 1 z - C.g 0 z).re + Real.log ‖z‖) := funext hid
    rw [heq] at ht
    simpa only [Complex.sub_re, Complex.ofReal_re] using ht
  let K : ℝ := C.l 1 - C.l 0 + 1
  have hK : ∀ᶠ z in U, (C.g 1 z - C.g 0 z).re + Real.log ‖z‖ < K :=
    hF.eventually (Iio_mem_nhds (by dsimp [K]; linarith))
  have hl : Tendsto (fun z : ℂ => Real.log ‖z‖) U atTop :=
    (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).mono_left inf_le_left
  have hlarge : ∀ᶠ z in U, (K + 2 * (P.g0 / P.n0 : ℝ) * Real.log 3 - c) /
      (1 - 2 * (P.g0 / P.n0 : ℝ)) < Real.log ‖z‖ := hl.eventually_gt_atTop _
  have hnorm : ∀ᶠ z in U, 1 ≤ ‖z‖ := (eventually_cobounded_le_norm (1 : ℝ)).filter_mono inf_le_left
  filter_upwards [hK, hlarge, hnorm] with z hzK hzL hzN
  have hbound := mul_le_mul_of_nonneg_left (Beta.log_norm_z₂_le hzN) (show 0 ≤ 2 * (P.g0 / P.n0 : ℝ) by positivity)
  have hineq := (div_lt_iff₀ heps).mp hzL
  simp only [Complex.sub_re] at hzK
  dsimp [lensPhase]
  nlinarith

end Curve
end CatalanCore.Uniform.Decay.Machine.RH


