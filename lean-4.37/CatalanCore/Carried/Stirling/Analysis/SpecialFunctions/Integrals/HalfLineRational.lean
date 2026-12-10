/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti






/-- The shifted inverse power `1 / (a + t) ^ (j + 2)` is integrable on `(0, ∞)` if and only if
`0 < a`: for `a ≤ 0` the pole `t = -a` lies in `[0, ∞)` and has order `j + 2 ≥ 2`. -/
theorem integrableOn_Ioi_one_div_add_pow_iff {a : ℝ} {j : ℕ} :
    IntegrableOn (fun t : ℝ ↦ 1 / (a + t) ^ (j + 2)) (Ioi 0) ↔ 0 < a := by
  have himg : (fun t : ℝ ↦ a + t) '' Ioi (0 : ℝ) = Ioi a := by
    rw [image_const_add_Ioi, add_zero]
  have htr : IntegrableOn (fun t : ℝ ↦ 1 / (a + t) ^ (j + 2)) (Ioi 0) ↔
      IntegrableOn (fun u : ℝ ↦ 1 / u ^ (j + 2)) (Ioi a) := by
    rw [← himg, (measurePreserving_add_left volume a).integrableOn_image
      (measurableEmbedding_addLeft a)]
    simp only [Function.comp_def]
  rw [htr]
  have hrpow {c : ℝ} (hc : 0 ≤ c) :
      IntegrableOn (fun u : ℝ ↦ 1 / u ^ (j + 2)) (Ioi c) ↔
        IntegrableOn (fun u : ℝ ↦ u ^ (-(j + 2 : ℝ))) (Ioi c) :=
    integrableOn_congr_fun (fun u hu ↦ by
      have hu0 : 0 < u := hc.trans_lt hu
      rw [show -(j + 2 : ℝ) = -(((j + 2 : ℕ) : ℝ)) by push_cast; ring, rpow_neg hu0.le,
        rpow_natCast, one_div]) measurableSet_Ioi
  refine ⟨fun h ↦ ?_, fun ha ↦ (hrpow ha.le).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) ha)⟩
  by_contra! ha
  exact not_integrableOn_Ioi_rpow (-(j + 2 : ℝ))
    ((hrpow le_rfl).mp (h.mono_set (Ioi_subset_Ioi ha)))

/-- For `0 ≤ a` and `j : ℕ`, `∫_{t > 0} 1 / (a + t) ^ (j + 2) dt = 1 / ((j + 1) * a ^ (j + 1))`
(at `a = 0` the integrand is not integrable and both sides vanish). -/
theorem integral_Ioi_one_div_add_pow {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    ∫ t : ℝ in Ioi 0, 1 / (a + t) ^ (j + 2) = 1 / ((j + 1 : ℝ) * a ^ (j + 1)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [integral_undef (mt integrableOn_Ioi_one_div_add_pow_iff.mp (lt_irrefl 0))]
    simp [zero_pow (Nat.succ_ne_zero j)]
  · have himg : (fun t : ℝ ↦ a + t) '' Ioi (0 : ℝ) = Ioi a := by
      rw [image_const_add_Ioi, add_zero]
    rw [← (measurePreserving_add_left volume a).setIntegral_image_emb
      (measurableEmbedding_addLeft a) (fun u : ℝ ↦ 1 / u ^ (j + 2)) (Ioi 0), himg]
    have hcongr : ∫ u : ℝ in Ioi a, 1 / u ^ (j + 2) =
        ∫ u : ℝ in Ioi a, u ^ (-(j + 2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have hu0 : 0 < u := ha'.trans hu
        rw [show -(j + 2 : ℝ) = -(((j + 2 : ℕ) : ℝ)) by push_cast; ring, rpow_neg hu0.le,
          rpow_natCast, one_div]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith) ha',
      show -(j + 2 : ℝ) + 1 = -(((j + 1 : ℕ) : ℝ)) by push_cast; ring,
      rpow_neg ha'.le, rpow_natCast]
    push_cast
    field_simp [ha'.ne']

end TauCeti
