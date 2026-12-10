/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Proofs adapted from TauCeti/Analysis/Calculus/DerivativeTest.lean,
TauCeti/Analysis/Calculus/Taylor/Integral.lean, and
TauCeti/Analysis/InnerProductSpace/Laplacian/LocalExtr.lean.
No Tau Ceti module is imported.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology Set InnerProductSpace Laplacian

/-- The necessary second derivative test on the real line. -/
theorem real_second_derivative_nonpos {g : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt g a) (hm : IsLocalMax g a) : deriv (deriv g) a ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hd : deriv g a = 0 := hm.deriv_eq_zero
  have hmin : IsLocalMin g a := isLocalMin_of_deriv_deriv_pos h hd hc
  have heq : g =ᶠ[𝓝 a] fun _ => g a := by
    filter_upwards [hm, hmin] with y hy hy' using le_antisymm hy hy'
  have hder : deriv g =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [heq.deriv] with y hy
    simpa using hy
  have hz : deriv (deriv g) a = 0 := by rw [hder.deriv_eq]; simp
  linarith

/-- Differentiating the first derivative of a restriction to a line gives the diagonal Hessian. -/
theorem hasDerivAt_line_derivative {f : ℂ → ℝ} {x w : ℂ}
    (hD : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    HasDerivAt (deriv fun t : ℝ => f (x + t • w))
      (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hev : (fun t : ℝ => fderiv ℝ f (x + t • w) w) =ᶠ[𝓝 0]
      deriv (fun t : ℝ => f (x + t • w)) := by
    filter_upwards [(hline 0).continuousAt.tendsto.eventually (by simpa using hf)] with t ht
    exact ht.deriv_comp_add_smul.symm
  have hD' : DifferentiableAt ℝ (fderiv ℝ f) (x + (0 : ℝ) • w) := by simpa using hD
  simpa using ((hD'.hasFDerivAt.comp_hasDerivAt 0 (hline 0)).clm_apply
    (hasDerivAt_const 0 w)).congr_of_eventuallyEq hev.symm

/-- At an interior local maximum each diagonal Hessian entry is nonpositive. -/
theorem diagonal_second_derivative_nonpos {f : ℂ → ℝ} {x : ℂ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hm : IsLocalMax f x) (w : ℂ) :
    fderiv ℝ (fderiv ℝ f) x w w ≤ 0 := by
  by_cases hD : DifferentiableAt ℝ (fderiv ℝ f) x
  · let a : ℝ → ℂ := fun t => x + t • w
    have ha (t : ℝ) : HasDerivAt a w t := by
      simpa only [a, id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    have ha0 : a 0 = x := by simp [a]
    have hsecond : deriv (deriv (f ∘ a)) 0 = fderiv ℝ (fderiv ℝ f) x w w :=
      (hasDerivAt_line_derivative hD hf).deriv
    have hma : IsLocalMax f (a 0) := ha0.symm ▸ hm
    have hc : ContinuousAt f (a 0) := ha0.symm ▸ hf.self_of_nhds.continuousAt
    have h := real_second_derivative_nonpos (hc.comp (ha 0).continuousAt)
      (hma.comp_continuous (ha 0).continuousAt)
    rwa [hsecond] at h
  · simp [fderiv_zero_of_not_differentiableAt hD]

/-- A strictly positive Laplacian rules out an interior local maximum. -/
theorem not_localMax_of_laplacian_pos {f : ℂ → ℝ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f x) (hpos : 0 < Δ f x) : ¬ IsLocalMax f x := by
  intro hm
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h₁ := diagonal_second_derivative_nonpos hd hm (1 : ℂ)
  have hI := diagonal_second_derivative_nonpos hd hm Complex.I
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hpos
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
  linarith

/-- At a right-sided local maximum the right derivative is nonpositive. -/
theorem right_derivative_nonpos_at_localMax {f : ℝ → ℝ} {v a : ℝ}
    (hm : IsLocalMaxOn f (Ici a) a) (hf : HasDerivWithinAt f v (Ici a) a) : v ≤ 0 := by
  have hy : (1 : ℝ) ∈ posTangentConeAt (Ici a) a :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [segment_eq_Icc (by linarith)]
      exact Icc_subset_Ici_self)
  simpa using hm.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt hy

end CatalanCore.Uniform.Decay.Machine.RH

