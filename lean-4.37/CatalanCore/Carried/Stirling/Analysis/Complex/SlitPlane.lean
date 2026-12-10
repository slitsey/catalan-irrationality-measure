/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

public section

open Complex
open scoped NNReal

namespace TauCeti






















/-- Translating a point of the slit plane by a nonnegative real number keeps it in the slit
plane. -/
theorem ofReal_add_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ∈ slitPlane := by
  refine (mem_slitPlane_iff.mp hz).imp (fun h ↦ ?_) (fun h ↦ by simpa using h)
  rw [add_re, ofReal_re]
  positivity

/-- Translating a point of the slit plane on the right by a nonnegative real number keeps it in the
slit plane. -/
theorem add_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ∈ slitPlane := by
  simpa only [add_comm] using ofReal_add_mem_slitPlane hz ht


/-- Translating a point of `slitPlane ∪ {0}` by a positive real number lands in the slit
plane. -/
theorem ofReal_add_mem_slitPlane_of_mem_union {z : ℂ} (hz : z ∈ slitPlane ∪ {0}) {t : ℝ}
    (ht : 0 < t) : (t : ℂ) + z ∈ slitPlane := by
  rcases hz with hz | rfl
  · exact ofReal_add_mem_slitPlane hz ht.le
  · simpa using ht





/-- On a small ball around a point of the slit plane, the distance from `w` to the point `-x`
of the closed negative half-axis is bounded below by a fixed multiple of `1 + x`. -/
theorem exists_pos_forall_mem_ball_mul_one_add_le_norm_add {z : ℂ} (hz : z ∈ slitPlane) :
    ∃ c > 0, ∀ w ∈ Metric.ball z c, ∀ x : ℝ≥0, c * (1 + (x : ℝ)) ≤ ‖w + ((x : ℝ) : ℂ)‖ := by
  -- First a bound at `z` itself, then halve the constant to absorb the displacement `w - z`.
  obtain ⟨c, hc, hzc⟩ : ∃ c > 0, ∀ x : ℝ, 0 ≤ x → c * (1 + x) ≤ ‖z + (x : ℂ)‖ := by
    have hre (x : ℝ) : z.re + x ≤ ‖z + (x : ℂ)‖ := by
      simpa using Complex.re_le_norm (z + (x : ℂ))
    rcases mem_slitPlane_iff.mp hz with hpos | him
    · refine ⟨min z.re 1, lt_min hpos one_pos, fun x hx => (hre x).trans' ?_⟩
      nlinarith [min_le_left z.re 1, min_le_right z.re 1,
        mul_nonneg (sub_nonneg.2 (min_le_right z.re 1)) hx]
    · have _ : 0 < |z.im| := abs_pos.mpr him
      have hu : 0 ≤ |z.re| := abs_nonneg _
      refine ⟨min (|z.im| / (2 * |z.re| + 2)) (1 / 4), lt_min (by positivity) (by norm_num),
        fun x hx => ?_⟩
      rcases le_or_gt x (2 * |z.re| + 1) with hxu | hxu
      · have him_le : |z.im| ≤ ‖z + (x : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (z + (x : ℂ))
        calc min (|z.im| / (2 * |z.re| + 2)) (1 / 4) * (1 + x)
            ≤ |z.im| / (2 * |z.re| + 2) * (2 * |z.re| + 2) :=
              mul_le_mul (min_le_left _ _) (by linarith) (by linarith) (by positivity)
          _ = |z.im| := div_mul_cancel₀ _ (by positivity)
          _ ≤ ‖z + (x : ℂ)‖ := him_le
      · refine (hre x).trans' ?_
        nlinarith [min_le_right (|z.im| / (2 * |z.re| + 2)) (1 / 4), neg_abs_le z.re,
          lt_min_iff.mp (lt_min (by positivity : (0 : ℝ) < |z.im| / (2 * |z.re| + 2))
            (by norm_num : (0 : ℝ) < 1 / 4))]
  refine ⟨c / 2, half_pos hc, fun w hw x => ?_⟩
  have hwz : ‖z - w‖ < c / 2 := by rwa [← dist_eq_norm, dist_comm]
  have htri : ‖z + ((x : ℝ) : ℂ)‖ ≤ ‖w + ((x : ℝ) : ℂ)‖ + ‖z - w‖ := by
    convert norm_add_le (w + ((x : ℝ) : ℂ)) (z - w) using 2
    ring
  nlinarith [hzc x x.coe_nonneg, x.coe_nonneg]

/-- For `x ∈ slitPlane`, `‖t + x‖` grows at least linearly: `c (1 + t) ≤ ‖t + x‖` for `t ≥ 0`. -/
theorem exists_pos_mul_one_add_le_norm_ofReal_add {x : ℂ} (hx : x ∈ slitPlane) :
    ∃ c, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖(t : ℂ) + x‖ := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hx
  refine ⟨c, hc, fun t ht => ?_⟩
  rw [add_comm (t : ℂ)]
  exact h x (Metric.mem_ball_self hc) ⟨t, ht⟩

/-- On a compact subset of the slit plane, `‖z + t‖` is uniformly bounded below by a positive
multiple of `1 + t` for all `t ≥ 0`. -/
theorem exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ slitPlane) :
    ∃ c > 0, ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖z + (t : ℂ)‖ := by
  choose r hr_pos hr using fun z : K ↦
    exists_pos_forall_mem_ball_mul_one_add_le_norm_add (hsub z.property)
  have hcov : K ⊆ ⋃ z : K, Metric.ball (z : ℂ) (r z) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball (z : ℂ) (r z))
    (fun _ ↦ Metric.isOpen_ball) hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
    exact False.elim (by simpa using hs hz)
  · refine ⟨s.inf' hne r, (Finset.lt_inf'_iff hne).mpr fun z _ ↦ hr_pos z, fun z hz t ht ↦ ?_⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact (mul_le_mul_of_nonneg_right (s.inf'_le r hw) (by linarith)).trans (hr w z hzw ⟨t, ht⟩)




end TauCeti

namespace Complex

/-- A point off the slit plane is real. -/
theorem im_eq_zero_of_notMem_slitPlane {z : ℂ} (hz : z ∉ slitPlane) : z.im = 0 :=
  by_contra fun h => hz (mem_slitPlane_iff.mpr (Or.inr h))


/-- A complex number lies in the slit plane if and only if no nonnegative real translate
vanishes. -/
theorem mem_slitPlane_iff_add_ofReal_ne_zero {z : ℂ} :
    z ∈ slitPlane ↔ ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ≠ 0 := by
  refine ⟨fun hz t ht ↦ slitPlane_ne_zero (TauCeti.add_ofReal_mem_slitPlane hz ht),
    fun h ↦ by_contra fun hz ↦ ?_⟩
  have him : z.im = 0 := im_eq_zero_of_notMem_slitPlane hz
  have hre : z.re ≤ 0 := le_of_not_gt fun hp ↦ hz (mem_slitPlane_iff.mpr (Or.inl hp))
  refine h (-z.re) (neg_nonneg.mpr hre) ?_
  apply Complex.ext <;> simp [him]
















end Complex

end
