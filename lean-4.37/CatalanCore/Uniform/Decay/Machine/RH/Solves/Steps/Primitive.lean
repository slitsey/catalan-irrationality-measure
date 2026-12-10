/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license.
The primitive comparison proof is adapted from
TauCeti/Analysis/Complex/HasPrimitives/Basic.lean,
DifferentiableOn.exists_hasDerivAt_eqOn_ball_inter.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Metric

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- A primitive of an analytic integrand on a convex part of a disc extends to the disc. -/
theorem primitive_eq_on_convex_inter {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} {U : Set ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hU : Convex ℝ U)
    (hf : ∀ z ∈ ball c r ∩ U, HasDerivWithinAt f (g z) (ball c r ∩ U) z) :
    ∃ G : ℂ → ℂ, (∀ z ∈ ball c r, HasDerivAt G (g z) z) ∧ EqOn G f (ball c r ∩ U) := by
  obtain ⟨P, hP⟩ := hg.isExactOn_ball
  rcases (ball c r ∩ U).eq_empty_or_nonempty with hV | ⟨z₀, hz₀⟩
  · exact ⟨P, hP, by simp [hV]⟩
  refine ⟨fun z => P z + (f z₀ - P z₀), fun z hz => (hP z hz).add_const _, fun z hz => ?_⟩
  have hderiv (w) (hw : w ∈ ball c r ∩ U) :
      HasDerivWithinAt (f - P) 0 (ball c r ∩ U) w := by
    simpa using (hf w hw).sub (hP w hw.1).hasDerivWithinAt
  have h := ((convex_ball c r).inter hU).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ => norm_zero.le) hz₀ hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Pi.sub_apply, Pi.sub_apply] at h
  simp [← h]

/-- The open upper half of a disc is dense in its closed upper half. -/
theorem upper_ball_subset_closure (c : ℂ) (r : ℝ) :
    ball c r ∩ {z : ℂ | 0 ≤ z.im} ⊆ closure (ball c r ∩ {z : ℂ | 0 < z.im}) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := min ε (r - dist z c) / 2
  have hd : 0 < d := by dsimp [d]; exact half_pos (lt_min hε (sub_pos.mpr (mem_ball.mp hz.1)))
  have hdε : d < ε := by have := min_le_left ε (r - dist z c); dsimp [d]; linarith
  have hdr : d < r - dist z c := by
    have := min_le_right ε (r - dist z c)
    have hgap : 0 < r - dist z c := sub_pos.mpr (mem_ball.mp hz.1)
    dsimp [d]
    linarith
  let w : ℂ := z + (d : ℂ) * Complex.I
  have hdist : dist w z = d := by
    simp [w, dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · apply mem_ball.mpr
    calc
      dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
      _ < r := by rw [hdist]; linarith
  · dsimp [w]
    simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    have hznonneg : 0 ≤ z.im := hz.2
    linarith
  · rw [dist_comm, hdist]
    exact hdε

/-- A continuous upper-half-plane function with analytically continuing derivative has an
analytic continuation through every boundary point in the disc. -/
theorem primitive_extend_upper {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (ball c r))
    (hf : ∀ z ∈ ball c r, 0 < z.im → HasDerivAt f (g z) z)
    (hfc : ContinuousOn f (ball c r ∩ {z : ℂ | 0 ≤ z.im})) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball c r) ∧
      EqOn G f (ball c r ∩ {z : ℂ | 0 ≤ z.im}) := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := by
    exact convex_halfSpace_im_gt 0
  obtain ⟨G, hG, hEq⟩ := primitive_eq_on_convex_inter hg hconv
    (fun z hz => (hf z hz.1 hz.2).hasDerivWithinAt)
  have hd : DifferentiableOn ℂ G (ball c r) := fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  refine ⟨G, hd, hEq.of_subset_closure (hd.continuousOn.mono inter_subset_left) hfc
    (fun z hz => ⟨hz.1, (show 0 < z.im from hz.2).le⟩) (upper_ball_subset_closure c r)⟩

#print axioms primitive_extend_upper

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

