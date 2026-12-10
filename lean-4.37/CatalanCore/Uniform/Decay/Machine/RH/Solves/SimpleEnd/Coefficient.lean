module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Boundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Scalar

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set

set_option maxHeartbeats 600000 in
theorem coefficient_axis (right : Bool) {b : ℂ → ℂ} {d : ℝ → ℂ} {e : ℝ}
    (hb : ContinuousAt b (e : ℂ)) (hb0 : b e ≠ 0)
    (hR : ∀ᶠ x : ℝ in 𝓝[>] e, d x = 2 * b x * ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ))
    (hL : ∀ᶠ x : ℝ in 𝓝[<] e, d x = 2 * b x * ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ))
    (hBand : if right then (∀ᶠ x : ℝ in 𝓝[>] e, (d x).re = 0)
      else (∀ᶠ x : ℝ in 𝓝[<] e, (d x).re = 0))
    (hGap : if right then (∀ᶠ x : ℝ in 𝓝[<] e, (d x).re < 0)
      else (∀ᶠ x : ℝ in 𝓝[>] e, 0 < (d x).re)) :
    ∃ a : ℝ, 0 < a ∧ b e = endLeading right a ∧
      (if right then (∀ᶠ x : ℝ in 𝓝[>] e, (b x).re = 0)
       else (∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0)) := by
  have htR : Tendsto (fun x : ℝ => b x) (𝓝[>] e) (𝓝 (b e)) :=
    hb.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have htL : Tendsto (fun x : ℝ => b x) (𝓝[<] e) (𝓝 (b e)) :=
    hb.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  cases right
  · have hbi : ∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0 := by
      filter_upwards [hL, hBand, self_mem_nhdsWithin] with x hd hb hx
      have hp : ((x - e : ℝ) : ℂ) = -((e - x : ℝ) : ℂ) := by push_cast; ring
      have he := congrArg Complex.re hd
      rw [hp, negative_real_half_re (sub_pos.mpr hx).le] at he
      have hr : 0 < (e - x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx) _
      have hz : (b x).im * (e - x) ^ (1 / 2 : ℝ) = 0 := by nlinarith [he, hb]
      exact (mul_eq_zero.mp hz).resolve_right hr.ne'
    have hbr : ∀ᶠ x : ℝ in 𝓝[>] e, 0 < (b x).re := by
      filter_upwards [hR, hGap, self_mem_nhdsWithin] with x hd hg hx
      have he := congrArg Complex.re hd
      rw [positive_real_half_re (sub_pos.mpr hx).le] at he
      have hr : 0 < (x - e) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx) _
      have hp : 0 < (b x).re * (x - e) ^ (1 / 2 : ℝ) := by nlinarith [he, hg]
      exact (mul_pos_iff_of_pos_right hr).mp hp
    have hi0 : (b e).im = 0 := by
      have ht : Tendsto (fun x : ℝ => (b x).im) (𝓝[<] e) (𝓝 (b e).im) := by
        simpa only [Function.comp_def] using (Complex.continuous_im.tendsto (b e)).comp htL
      exact le_antisymm (le_of_tendsto ht (hbi.mono fun x hx => hx.le))
        (ge_of_tendsto ht (hbi.mono fun x hx => hx.ge))
    have hre : 0 ≤ (b e).re := by
      have ht : Tendsto (fun x : ℝ => (b x).re) (𝓝[>] e) (𝓝 (b e).re) := by
        simpa only [Function.comp_def] using (Complex.continuous_re.tendsto (b e)).comp htR
      exact ge_of_tendsto ht (hbr.mono fun x hx => hx.le)
    have hre0 : 0 < (b e).re := by
      by_contra h
      apply hb0
      exact Complex.ext (le_antisymm (le_of_not_gt h) hre) hi0
    refine ⟨(b e).re, hre0, ?_, hbi⟩
    apply Complex.ext <;> simp [endLeading, hi0]
  · have hbr : ∀ᶠ x : ℝ in 𝓝[>] e, (b x).re = 0 := by
      filter_upwards [hR, hBand, self_mem_nhdsWithin] with x hd hb hx
      have he := congrArg Complex.re hd
      rw [positive_real_half_re (sub_pos.mpr hx).le] at he
      have hr : 0 < (x - e) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx) _
      have hz : (b x).re * (x - e) ^ (1 / 2 : ℝ) = 0 := by nlinarith [he, hb]
      exact (mul_eq_zero.mp hz).resolve_right hr.ne'
    have hbi : ∀ᶠ x : ℝ in 𝓝[<] e, 0 < (b x).im := by
      filter_upwards [hL, hGap, self_mem_nhdsWithin] with x hd hg hx
      have hp : ((x - e : ℝ) : ℂ) = -((e - x : ℝ) : ℂ) := by push_cast; ring
      have he := congrArg Complex.re hd
      rw [hp, negative_real_half_re (sub_pos.mpr hx).le] at he
      have hr : 0 < (e - x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx) _
      have hh : 0 < (b x).im * (e - x) ^ (1 / 2 : ℝ) := by nlinarith [he, hg]
      exact (mul_pos_iff_of_pos_right hr).mp hh
    have hr0 : (b e).re = 0 := by
      have ht : Tendsto (fun x : ℝ => (b x).re) (𝓝[>] e) (𝓝 (b e).re) := by
        simpa only [Function.comp_def] using (Complex.continuous_re.tendsto (b e)).comp htR
      exact le_antisymm (le_of_tendsto ht (hbr.mono fun x hx => hx.le))
        (ge_of_tendsto ht (hbr.mono fun x hx => hx.ge))
    have him : 0 ≤ (b e).im := by
      have ht : Tendsto (fun x : ℝ => (b x).im) (𝓝[<] e) (𝓝 (b e).im) := by
        simpa only [Function.comp_def] using (Complex.continuous_im.tendsto (b e)).comp htL
      exact ge_of_tendsto ht (hbi.mono fun x hx => hx.le)
    have him0 : 0 < (b e).im := by
      by_contra h
      apply hb0
      exact Complex.ext hr0 (le_antisymm (le_of_not_gt h) him)
    refine ⟨(b e).im, him0, ?_, hbr⟩
    apply Complex.ext <;> simp [endLeading, hr0]

theorem quotient_real_of_axes {x y : ℂ}
    (h : (x.re = 0 ∧ y.re = 0) ∨ (x.im = 0 ∧ y.im = 0)) :
    star (x / y) = x / y := by
  have hi : (x / y).im = 0 := by
    rcases h with h | h <;> simp [Complex.div_im, h.1, h.2]
  change (starRingEnd ℂ) (x / y) = x / y
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, hi, neg_zero]

theorem coefficient_real_trace (right : Bool) {b : ℂ → ℂ} {e a : ℝ}
    (haxis : b e = endLeading right a)
    (hband : if right then (∀ᶠ x : ℝ in 𝓝[>] e, (b x).re = 0)
      else (∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0)) :
    (if right then (∀ᶠ x : ℝ in 𝓝[>] e, star (b x / b e) = b x / b e)
      else (∀ᶠ x : ℝ in 𝓝[<] e, star (b x / b e) = b x / b e)) := by
  cases right
  · filter_upwards [hband] with x hx
    apply quotient_real_of_axes (Or.inr ⟨hx, ?_⟩)
    rw [haxis]
    simp [endLeading]
  · filter_upwards [hband] with x hx
    apply quotient_real_of_axes (Or.inl ⟨hx, ?_⟩)
    rw [haxis]
    simp [endLeading]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
