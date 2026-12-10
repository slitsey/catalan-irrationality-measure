module

public import Mathlib
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Quotient

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Metric Function

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- A multiplier tending to one preserves the first coefficient at infinity exactly. -/
theorem coefficient_mul_one {l : Filter ℂ} {f q : ℂ → ℂ} {c : ℂ}
    (hc : Tendsto (fun z => z * f z) l (𝓝 c)) (hq : Tendsto q l (𝓝 1)) :
    Tendsto (fun z => z * (f z * q z)) l (𝓝 c) := by
  simpa only [mul_one, mul_assoc] using hc.mul hq

/-- Cauchy's first-coefficient bound in inverse coordinates. The coefficient may be read
along any nontrivial filter tending to infinity, including only the upper half plane. -/
theorem coefficient_bound {U : Set ℂ} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hU : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → w⁻¹ ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hb : ∀ z ∈ U, ‖f z‖ ≤ A)
    {l : Filter ℂ} [l.NeBot] (hl : l ≤ cobounded ℂ) {c : ℂ}
    (hc : Tendsto (fun z => z * f z) l (𝓝 c)) : ‖c‖ ≤ A / r := by
  classical
  let u : ℂ → ℂ := fun w => f w⁻¹
  let L : ℂ := limUnder (𝓝[≠] (0 : ℂ)) u
  let G : ℂ → ℂ := update u 0 L
  have hu : DifferentiableOn ℂ u (ball 0 r \ {0}) :=
    hf.comp (fun w hw => (differentiableAt_inv hw.2).differentiableWithinAt)
      (fun w hw => hU w hw.1 hw.2)
  have huB : BddAbove (norm ∘ u '' (ball 0 r \ {0})) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hb w⁻¹ (hU w hw.1 hw.2)
  have hG : DifferentiableOn ℂ G (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) hr) hu huB
  have hGL : Tendsto G (𝓝 0) (𝓝 L) := by
    simpa [G] using (hG.differentiableAt (ball_mem_nhds (0 : ℂ) hr)).continuousAt.tendsto
  have hinv : Tendsto (fun z : ℂ => z⁻¹) l (𝓝 0) :=
    (tendsto_inv₀_cobounded (α := ℂ)).mono_left hl
  have hne : ∀ᶠ z in l, z ≠ 0 := (LimitProof.eventually_ne_cobounded 0).filter_mono hl
  have hGeq {z : ℂ} (hz : z ≠ 0) : G z⁻¹ = f z := by
    simp [G, u, inv_ne_zero hz]
  have hLf : Tendsto f l (𝓝 L) := (hGL.comp hinv).congr' (hne.mono fun z hz => hGeq hz)
  have hfzero : Tendsto f l (𝓝 0) := by
    have hh := hinv.mul hc
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hne] with z hz
    simp [← mul_assoc, hz]
  have hL : L = 0 := tendsto_nhds_unique hLf hfzero
  have hGzero : G 0 = 0 := by simp [G, hL]
  have hGb : ∀ w ∈ ball (0 : ℂ) r, ‖G w‖ ≤ A := by
    intro w hw
    by_cases hw0 : w = 0
    · simpa [hw0, hGzero] using hA
    · simpa [G, u, hw0] using hb w⁻¹ (hU w hw hw0)
  have hmap : MapsTo G (ball 0 r) (closedBall (G 0) A) := by
    intro w hw
    simpa [mem_closedBall, hGzero, dist_eq_norm] using hGb w hw
  have hnorminv : Tendsto (fun z : ℂ => ‖z⁻¹‖) l (𝓝 (0 : ℝ)) := by simpa using hinv.norm
  have hest : ∀ᶠ z in l, ‖z * f z‖ ≤ A / r := by
    filter_upwards [hne, hnorminv.eventually (gt_mem_nhds hr)] with z hz hzr
    have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG hmap
      (show z⁻¹ ∈ ball (0 : ℂ) r by simpa [mem_ball, dist_eq_norm] using hzr)
    have hsn : ‖f z‖ ≤ A / r * ‖z‖⁻¹ := by
      simpa [hGeq hz, hGzero, dist_eq_norm, norm_inv] using hs
    calc
      ‖z * f z‖ = ‖z‖ * ‖f z‖ := norm_mul _ _
      _ ≤ ‖z‖ * (A / r * ‖z‖⁻¹) := mul_le_mul_of_nonneg_left hsn (norm_nonneg _)
      _ = A / r := by field_simp
  exact le_of_tendsto hc.norm hest

#print axioms coefficient_bound

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
