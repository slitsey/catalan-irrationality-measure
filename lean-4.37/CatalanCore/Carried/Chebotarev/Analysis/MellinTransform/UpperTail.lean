/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.Analysis.MellinTransform.Basic
import CatalanCore.Carried.Chebotarev.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit true

public section

open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology

namespace TauCeti

/-- A cutoff below `a > 0` gives Mellin convergence, log-weighted convergence, and the complex
derivative in its strip. -/
private theorem upperTail_mellin_regular {g : ℝ → ℂ} {r a : ℝ} (ha : 0 < a) {s : ℂ}
    (hg : LocallyIntegrableOn g (Ici a)) (hO : g =O[atTop] fun t ↦ t ^ r)
    (hs : r < s.re) :
    MellinConvergent ((Ici a).indicator g) (-s) ∧
      MellinConvergent (fun t : ℝ ↦ Real.log t • (Ici a).indicator g t) (-s) ∧
      HasDerivAt (mellin ((Ici a).indicator g))
        (mellin (fun t : ℝ ↦ Real.log t • (Ici a).indicator g t) (-s)) (-s) := by
  have hlocal : LocallyIntegrableOn ((Ici a).indicator g) (Ioi 0) :=
    hg.indicator_of_isClosed measurableSet_Ici.nullMeasurableSet
      isOpen_Ioi.isLocallyClosed isClosed_Ici Set.inter_subset_right (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact fun hn ↦ (hn ht).elim)
  have htop : (Ici a).indicator g =O[atTop] fun t ↦ t ^ (-(-r)) := by
    rw [neg_neg]
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop a] with t ht
    exact (Set.indicator_of_mem ht g).symm
  have hbot : (Ici a).indicator g =O[𝓝[>] 0] fun t ↦ t ^ (-((-s).re - 1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    simp only [Set.indicator_of_notMem (Set.notMem_Ici.mpr ht.2) g,
      norm_zero, zero_mul, le_refl]
  have hstrip : (-s).re < -r := by simpa using hs
  exact ⟨mellinConvergent_of_isBigO_rpow hlocal htop hstrip hbot (sub_one_lt (-s).re),
    mellin_hasDerivAt_of_isBigO_rpow hlocal htop hstrip hbot (sub_one_lt (-s).re)⟩

/-- **Holomorphy of an integral against `t ^ (-(s + 1))`.** If `a > 0` and `g` is `O(t ^ r)` at
infinity, then `s ↦ ∫ t in Set.Ioi a, g t * t ^ (-(s + 1))` is complex-differentiable on `r < Re s`.
No local-integrability hypothesis is needed: if it fails, all these Bochner integrals are zero. -/
theorem differentiableOn_integral_mul_cpow_of_isBigO {g : ℝ → ℂ} {r a : ℝ} (ha : 0 < a)
    (hO : g =O[atTop] fun t ↦ t ^ r) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1)))
      {s | r < s.re} := by
  classical
  by_cases hg : LocallyIntegrableOn g (Set.Ici a)
  · intro s hs
    have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin ((Set.Ici a).indicator g) (-z)) s :=
      (upperTail_mellin_regular ha hg hO hs).2.2.differentiableAt.comp s differentiableAt_id.neg
    simpa only [mellin_indicator_Ici _ ha.le, smul_eq_mul, neg_add', mul_comm] using
      hmellin.differentiableWithinAt
  · have hzero (s : ℂ) :
        (∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1))) = 0 := by
      apply integral_undef
      intro hi
      apply hg
      have hi' : IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-(s + 1))) (Set.Ici a) :=
        (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi
      have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s + 1)) (Set.Ici a) :=
        Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
          Or.inl (by simpa using (ha.trans_le (Set.mem_Ici.mp ht)))
      refine (hi'.locallyIntegrableOn.mul_continuousOn hc isClosed_Ici.isLocallyClosed).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
        (ha.trans_le (Set.mem_Ici.mp ht)).ne')]
      simp
    have heq : (fun s : ℂ ↦ ∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1))) =
        fun _ ↦ (0 : ℂ) := funext hzero
    rw [heq]
    exact differentiableOn_const 0







end TauCeti
