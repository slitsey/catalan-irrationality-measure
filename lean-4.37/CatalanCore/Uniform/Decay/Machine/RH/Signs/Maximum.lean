module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.ClosedUpperPaths
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Extremum
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxHeartbeats 600000

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric Bornology InnerProductSpace Laplacian
open CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

/-- A strictly subharmonic perturbation with positive inward derivative on the real axis. -/
noncomputable def upperBarrier (z : ℂ) : ℝ := ‖z‖ ^ 2 + z.im

theorem contDiff_upperBarrier : ContDiff ℝ 2 upperBarrier :=
  (contDiff_norm_sq ℝ).add Complex.imCLM.contDiff

theorem laplacian_upperBarrier (z : ℂ) : Δ upperBarrier z = 4 := by
  have hnorm : ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have him : HarmonicAt Complex.im z := (analyticAt_id : AnalyticAt ℂ id z).harmonicAt_im
  change Δ ((fun w : ℂ => ‖w‖ ^ 2) + Complex.im) z = 4
  rw [hnorm.laplacian_add him.1, TauCeti.laplacian_norm_sq, him.2.self_of_nhds]
  norm_num [Complex.finrank_real_complex]

theorem hasDerivAt_upperBarrier_vertical (x : ℝ) :
    HasDerivAt (fun t : ℝ => upperBarrier ((x : ℂ) + (t : ℂ) * Complex.I)) 1 0 := by
  have hfun : (fun t : ℝ => upperBarrier ((x : ℂ) + (t : ℂ) * Complex.I)) =
      (fun t : ℝ => x ^ 2 + t ^ 2 + t) := by
    ext t
    simp only [upperBarrier, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  rw [hfun]
  convert ((hasDerivAt_const 0 (x ^ 2)).add ((hasDerivAt_id (0 : ℝ)).pow 2)).add
    (hasDerivAt_id (0 : ℝ)) using 1
  · ext t
    rfl
  · simp

/-- A small perturbation of a continuous function on a compact set still attains
its maximum at a point where the original function is positive. -/
theorem exists_positive_maximum_perturbation {K : Set ℂ} (hK : IsCompact K)
    {G : ℂ → ℝ} (hc : ContinuousOn G K) {p : ℂ} (hp : p ∈ K) (hGp : 0 < G p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ z ∈ K, 0 < G z ∧
      IsMaxOn (fun w => G w + ε * upperBarrier w) K z := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn contDiff_upperBarrier.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  let ε : ℝ := G p / (2 * (M + 1))
  have hε : 0 < ε := div_pos hGp (by positivity)
  have hsmall : ε * M < G p / 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hbound (w : ℂ) (hw : w ∈ K) : |ε * upperBarrier w| ≤ ε * M := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hM w hw) hε.le
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩
    (hc.add (continuous_const.mul contDiff_upperBarrier.continuous).continuousOn)
  refine ⟨ε, hε, z, hz, ?_, hmax⟩
  have hh := hmax hp
  change G p + ε * upperBarrier p ≤ G z + ε * upperBarrier z at hh
  have hpbound := abs_le.mp (hbound p hp)
  have hzbound := abs_le.mp (hbound z hz)
  linarith

/-- With nonnegative inward derivative wherever the real trace is positive,
a positive reachable region in the closed upper half plane is unbounded. -/
theorem reachable_closedUpper_unbounded {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im})
    (hh : HarmonicOnNhd G {z | 0 < z.im})
    (hnormal : ∀ x : ℝ, 0 < G x → ∃ d : ℝ, 0 ≤ d ∧
      HasDerivWithinAt (fun t : ℝ => G ((x : ℂ) + (t : ℂ) * Complex.I)) d (Ici 0) 0)
    {p : ℂ} (hp : p ∈ positiveClosedUpper G) :
    ¬ IsBounded {z | LipJoined (positiveClosedUpper G) p z} := by
  intro hbounded
  let K : Set ℂ := closure {z | LipJoined (positiveClosedUpper G) p z}
  have hK : IsCompact K := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbounded.closure⟩
  have hKupper : K ⊆ {z | 0 ≤ z.im} := closure_reachable_closedUpper
  have hpK : p ∈ K := subset_closure (LipJoined.refl hp)
  obtain ⟨ε, hε, z, hzK, hzG, hmax⟩ := exists_positive_maximum_perturbation hK
    (hc.mono hKupper) hpK hp.2
  have hzup : 0 ≤ z.im := hKupper hzK
  rcases eq_or_lt_of_le hzup with hzreal | hzpos
  · have hzeq : z = (z.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hzreal.symm
    obtain ⟨d, hd, hD⟩ := hnormal z.re (by simpa only [← hzeq] using hzG)
    obtain ⟨r, hr, hball⟩ := reachable_closedUpper_neighborhood hc hzK hzG
    let q : ℝ → ℂ := fun t => z + (t : ℂ) * Complex.I
    have hqT : Tendsto q (𝓝 (0 : ℝ)) (𝓝 z) := by
      have hqC : Continuous q := by dsimp [q]; fun_prop
      simpa [q] using hqC.tendsto 0
    have hlocal : IsLocalMaxOn (fun t : ℝ => G (q t) + ε * upperBarrier (q t)) (Ici 0) 0 := by
      filter_upwards [(hqT.eventually (ball_mem_nhds z hr)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht htpos
      have hqup : 0 ≤ (q t).im := by simpa [q, ← hzreal] using htpos
      have hqt : q t ∈ K := subset_closure (hball ⟨ht, hqup⟩)
      simpa [q] using hmax hqt
    have hDG : HasDerivWithinAt (fun t : ℝ => G (q t)) d (Ici 0) 0 := by
      dsimp only [q]
      rw [hzeq]
      exact hD
    have hDB : HasDerivAt (fun t : ℝ => upperBarrier (q t)) 1 0 := by
      dsimp only [q]
      rw [hzeq]
      exact hasDerivAt_upperBarrier_vertical z.re
    have hDu : HasDerivWithinAt (fun t : ℝ => G (q t) + ε * upperBarrier (q t)) (d + ε) (Ici 0) 0 := by
      convert hDG.add (hDB.hasDerivWithinAt.const_mul ε) using 1 <;> simp
    have hnonpos := right_derivative_nonpos_at_localMax hlocal hDu
    linarith
  · have hzint : z ∈ interior K := mem_interior_reachable_closure hc hzK hzG hzpos
    have hGz := hh z hzpos
    have hφ : ContDiffAt ℝ 2 (fun w : ℂ => ε * upperBarrier w) z :=
      (contDiff_const.mul contDiff_upperBarrier).contDiffAt
    have hΔ : Δ (fun w => G w + ε * upperBarrier w) z = 4 * ε := by
      change Δ (G + (fun w => ε * upperBarrier w)) z = 4 * ε
      rw [hGz.1.laplacian_add hφ, hGz.2.self_of_nhds]
      have heq : (fun w => ε * upperBarrier w) = ε • upperBarrier := by ext w; rfl
      rw [heq, laplacian_smul ε contDiff_upperBarrier.contDiffAt, laplacian_upperBarrier]
      simp [smul_eq_mul, mul_comm]
    exact not_localMax_of_laplacian_pos (hGz.1.add hφ) (by rw [hΔ]; positivity)
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hzint))

end CatalanCore.Uniform.Decay.Machine.RH



