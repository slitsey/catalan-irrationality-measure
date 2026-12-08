/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Tactic

@[expose] public section

/-! Carried from TauCeti/Analysis/Complex/HasPrimitives/Basic.lean, the product-domain
wedge additivity and derivative theorems only. Authorized carrying under C11.
No TauCeti package import. -/

open Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : ℂ → E}
theorem Complex.IsConservativeOn.wedgeIntegral_sub_wedgeIntegral_eq_of_mem_reProdIm
    {A B : Set ℝ} (hf : IsConservativeOn f (A ×ℂ B)) (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hcont : ContinuousOn f (A ×ℂ B)) {b z w : ℂ} (hb : b ∈ A ×ℂ B) (hz : z ∈ A ×ℂ B)
    (hw : w ∈ A ×ℂ B) : wedgeIntegral b w f - wedgeIntegral b z f = wedgeIntegral z w f := by
  set I₁ := ∫ x in b.re..w.re, f (x + b.im * I); set I₂ := I • ∫ y in b.im..w.im, f (w.re + y * I)
  set I₃ := ∫ x in b.re..z.re, f (x + b.im * I); set I₄ := I • ∫ y in b.im..z.im, f (z.re + y * I)
  set I₅ := ∫ x in z.re..w.re, f (x + z.im * I); set I₆ := I • ∫ y in z.im..w.im, f (w.re + y * I)
  set I₇ := ∫ x in z.re..w.re, f (x + b.im * I); set I₈ := I • ∫ y in b.im..z.im, f (w.re + y * I)
  have intH {x₁ x₂ y : ℝ} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hy : y ∈ B) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) volume x₁ x₂ :=
    (hcont.comp (by fun_prop) fun _ hx ↦
      ⟨by simpa using hA.uIcc_subset hx₁ hx₂ hx, by simpa using hy⟩).intervalIntegrable
  have intV {x y₁ y₂ : ℝ} (hx : x ∈ A) (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) :
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume y₁ y₂ :=
    (hcont.comp (by fun_prop) fun _ hy ↦
      ⟨by simpa using hx, by simpa using hB.uIcc_subset hy₁ hy₂ hy⟩).intervalIntegrable
  have hI₁ : I₁ = I₃ + I₇ := (intervalIntegral.integral_add_adjacent_intervals
    (intH hb.1 hz.1 hb.2) (intH hz.1 hw.1 hb.2)).symm
  have hI₂ : I₂ = I₈ + I₆ := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals (intV hw.1 hb.2 hz.2)
      (intV hw.1 hz.2 hw.2)]
  have hI₀ : I₇ - I₅ + I₈ - I₄ = 0 := by
    simpa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] using
      hf (z.re + b.im * I) (w.re + z.im * I) fun _ hp ↦
        ⟨hA.uIcc_subset hz.1 hw.1 (by simpa using hp.1),
          hB.uIcc_subset hb.2 hz.2 (by simpa using hp.2)⟩
  grind [wedgeIntegral]

theorem Complex.IsConservativeOn.hasDerivAt_wedgeIntegral_of_mem_reProdIm [CompleteSpace E]
    {A B : Set ℝ} (hf : IsConservativeOn f (A ×ℂ B)) (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hcont : ContinuousOn f (A ×ℂ B)) {b z : ℂ} (hb : b ∈ A ×ℂ B) (hz : A ×ℂ B ∈ 𝓝 z) :
    HasDerivAt (fun w ↦ wedgeIntegral b w f) (f z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hz
  refine (((hf.mono hball).hasDerivAt_wedgeIntegral (hcont.mono hball)
    (mem_ball_self hr)).const_add (wedgeIntegral b z f)).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  have := hf.wedgeIntegral_sub_wedgeIntegral_eq_of_mem_reProdIm hA hB hcont hb
    (mem_of_mem_nhds hz) hw
  grind


#print axioms Complex.IsConservativeOn.hasDerivAt_wedgeIntegral_of_mem_reProdIm

