module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Subpole
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.OnePoles

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem one_disc_intervals (e : Ends) {ρ : ℝ} (hL : ρ < 1 - e.s₂)
    (hR : ρ < e.m₁ - 1) (hρq : ρ < 1 / 2) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (1 : ℂ) ρ) (hx1 : x ≠ 1) :
    x ≠ 0 ∧ ((x ∈ e.interval 5 ∧ x < 1) ∨ (x ∈ e.interval 6 ∧ 1 < x)) := by
  have hn : |x - 1| < ρ := by
    simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using hx
  have hlo := (abs_lt.mp hn).1
  have hhi := (abs_lt.mp hn).2
  refine ⟨by linarith, ?_⟩
  rcases lt_or_gt_of_ne hx1 with hx | hx
  · exact Or.inl ⟨⟨by linarith, hx⟩, hx⟩
  · exact Or.inr ⟨⟨hx, by linarith⟩, hx⟩

theorem one_pairAverage_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) {ρ : ℝ}
    (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1) (hρq : ρ < 1 / 2) :
    DifferentiableOn ℂ (reflectedPair (pairAverage (y 0) (y 1)) (pairAverage (y 0) (y 1)))
      (ball (1 : ℂ) ρ \ {1}) := by
  apply pairAverage_reflected_holo hy 0 1
  intro x hx
  have hx1 : x ≠ 1 := by intro hh; apply hx.2; simp [hh]
  obtain ⟨hx0, hxL | hxR⟩ := one_disc_intervals e hL hR hρq hx.1 hx1
  · exact ⟨5,hxL.1,hx0,by simp [PairPreserved,Ends.sheet,Equiv.swap_apply_def]⟩
  · exact ⟨6,hxR.1,hx0,by simp [PairPreserved,Ends.sheet]⟩

theorem one_pairCoefficient_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) {ρ : ℝ}
    (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1) (hρq : ρ < 1 / 2) (b : Bool) :
    DifferentiableOn ℂ (reflectedPair (pairCoefficient (y 0) (y 1) 1 b)
      (pairCoefficient (y 0) (y 1) 1 b)) (ball (1 : ℂ) ρ \ {1}) := by
  have hd := pairCoefficient_holo 1 b (hy.y_holo 0) (hy.y_holo 1)
  apply reflectedPair_holo hd hd
  intro x hx
  have hx1 : x ≠ 1 := by intro hh; apply hx.2; simp [hh]
  have hxu := one_disc_intervals e hL hR hρq hx.1 hx1
  have hG : UpperGerm (y 0) x ∧ UpperGerm (y 1) x := by
    rcases hxu.2 with h | h
    · exact ⟨(hy.y_real 5 x h.1 hxu.1 0).1,(hy.y_real 5 x h.1 hxu.1 1).1⟩
    · exact ⟨(hy.y_real 6 x h.1 hxu.1 0).1,(hy.y_real 6 x h.1 hxu.1 1).1⟩
  have htrace : ∀ᶠ u : ℝ in 𝓝 x, u ≠ 1 ∧ star (y 0 u - y 1 u) =
      (if u < 1 then -(1 : ℂ) else 1) * (y 0 u - y 1 u) := by
    have hnear : ∀ᶠ u : ℝ in 𝓝 x, (u : ℂ) ∈ ball (1 : ℂ) ρ :=
      ((isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds hx.1)
    filter_upwards [hnear,isOpen_ne.mem_nhds hx1] with u hu hu1
    obtain ⟨hu0, huL | huR⟩ := one_disc_intervals e hL hR hρq hu hu1
    · have h0 : star (y 0 u) = y 1 u := by simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 5 u huL.1 hu0 0).2
      have h1 : star (y 1 u) = y 0 u := by simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 5 u huL.1 hu0 1).2
      refine ⟨hu1, ?_⟩
      rw [if_pos huL.2, star_sub, h0, h1]
      ring
    · have h0 : star (y 0 u) = y 0 u := by simpa [Ends.sheet] using (hy.y_real 6 u huR.1 hu0 0).2
      have h1 : star (y 1 u) = y 1 u := by simpa [Ends.sheet] using (hy.y_real 6 u huR.1 hu0 1).2
      refine ⟨hu1, ?_⟩
      rw [if_neg (not_lt.mpr huR.2.le), star_sub, h0, h1, one_mul]
  simpa only [Complex.ofReal_one, one_mul] using pairCoefficient_reflected_analytic b hx1 hG.1 hG.2 (by norm_num : (1 : ℝ) ^ 2 = 1) htrace

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
