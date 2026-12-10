module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.CbFactor

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The zero free trace and positive saturated trace fix the sign of the cubic coefficient. -/
theorem lensPhase_cb_coefficient {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (hA0 : A 0 ≠ 0)
    (hfactor : ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.re → 0 ≤ w.im →
      C.lensPhase ((C.cb : ℂ) + w ^ 2) = (w ^ 3 * A w).re) :
    (A 0).re = 0 ∧ 0 < (A 0).im := by
  have hcb1 : C.cb < 1 := by linarith [C.order.2.2.1]
  have ht₀ : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    ht₀.mono_left nhdsWithin_le_nhds
  have hright₀ : Tendsto (fun t : ℝ => C.cb + t ^ 2) (𝓝 0) (𝓝 C.cb) := by
    have hc : ContinuousAt (fun t : ℝ => C.cb + t ^ 2) 0 := by fun_prop
    simpa using hc.tendsto
  have hright : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), C.cb + t ^ 2 < 1 := (hright₀.eventually (Iio_mem_nhds hcb1)).filter_mono nhdsWithin_le_nhds
  have hre : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (A (t : ℂ)).re = 0 := by
    filter_upwards [ht.eventually hfactor, hright, self_mem_nhdsWithin] with t hf hb hpos
    change 0 < t at hpos
    have hh := hf (by simpa using hpos.le) (by simp)
    have hq : (C.cb : ℂ) + (t : ℂ) ^ 2 = ((C.cb + t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hq, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hh
    rw [C.lensPhase_eq_zero_on_free (C.cb + t ^ 2) ⟨by nlinarith [sq_nonneg t], hb.le⟩] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero 3 (ne_of_gt hpos))
  have hlimre : Tendsto (fun t : ℝ => (A (t : ℂ)).re) (𝓝[>] 0) (𝓝 (A 0).re) :=
    (Complex.continuous_re.continuousAt.comp hA.continuousAt).tendsto.comp ht
  have hlimzero : Tendsto (fun t : ℝ => (A (t : ℂ)).re) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
      (hre.mono fun t ht => ht.symm)
  have hzero : (A 0).re = 0 := tendsto_nhds_unique hlimre hlimzero
  have hti₀ : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * I) 0 := by fun_prop
    simpa using hc.tendsto
  have hti : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    hti₀.mono_left nhdsWithin_le_nhds
  have hleft₀ : Tendsto (fun t : ℝ => C.cb - t ^ 2) (𝓝 0) (𝓝 C.cb) := by
    have hc : ContinuousAt (fun t : ℝ => C.cb - t ^ 2) 0 := by fun_prop
    simpa using hc.tendsto
  have hleft : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), -1 < C.cb - t ^ 2 := (hleft₀.eventually (Ioi_mem_nhds C.order.2.1)).filter_mono nhdsWithin_le_nhds
  have him : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (A ((t : ℂ) * I)).im := by
    filter_upwards [hti.eventually hfactor, hleft, self_mem_nhdsWithin] with t hf hb hpos
    change 0 < t at hpos
    have hh := hf (by simp) (by simpa using hpos.le)
    have hq : (C.cb : ℂ) + ((t : ℂ) * I) ^ 2 = ((C.cb - t ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp [mul_pow, Complex.I_sq, sub_eq_add_neg]
    have hcubic : (((t : ℂ) * I) ^ 3 * A ((t : ℂ) * I)).re = t ^ 3 * (A ((t : ℂ) * I)).im := by
      simp [pow_succ, Complex.mul_re, Complex.mul_im]
    rw [hq, hcubic] at hh
    have hp := C.lensPhase_pos_on_saturated (C.cb - t ^ 2) ⟨hb.le, by nlinarith [sq_pos_of_pos hpos]⟩
    rw [hh] at hp
    have ht3 : 0 < t ^ 3 := pow_pos hpos 3
    nlinarith
  have hlimim : Tendsto (fun t : ℝ => (A ((t : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (A 0).im) :=
    (Complex.continuous_im.continuousAt.comp hA.continuousAt).tendsto.comp hti
  have hnonneg : 0 ≤ (A 0).im := ge_of_tendsto hlimim (him.mono fun t ht => ht.le)
  have hne : (A 0).im ≠ 0 := by
    intro h
    apply hA0
    apply Complex.ext <;> simp [hzero, h]
  exact ⟨hzero, lt_of_le_of_ne hnonneg hne.symm⟩

end Curve
end CatalanCore.Uniform.Decay.Machine.RH




