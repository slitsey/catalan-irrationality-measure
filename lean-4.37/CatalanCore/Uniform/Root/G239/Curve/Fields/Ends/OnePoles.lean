module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Pole
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.SheetReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem one_reflected_holo {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) (hk : k = 2 ∨ k = 3)
    {ρ : ℝ} (hL : ρ < 1 - e.s₂) (hR : ρ < e.m₁ - 1) (hρq : ρ < 1 / 2) :
    DifferentiableOn ℂ (reflectedPair (y k) (y k)) (ball (1 : ℂ) ρ \ {1}) := by
  apply sheet_reflected_holo hy k k
  intro x hx hx1
  have hn : |x - 1| < ρ := by
    simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using hx
  have hlo := (abs_lt.mp hn).1
  have hhi := (abs_lt.mp hn).2
  have hx0 : x ≠ 0 := by linarith
  rcases lt_or_gt_of_ne hx1 with hx | hx
  · refine ⟨5, ?_, hx0, ?_⟩
    · change e.s₂ < x ∧ x < 1
      exact ⟨by linarith, hx⟩
    · rcases hk with rfl | rfl <;> simp [Ends.sheet, Equiv.swap_apply_def]
  · refine ⟨6, ?_, hx0, ?_⟩
    · change 1 < x ∧ x < e.m₁
      exact ⟨hx, by linarith⟩
    · simp [Ends.sheet]

theorem one_spectator_poles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    PoleAt 0 1 (y 2) ∧ PoleAt (-P.q0 / P.n0) 1 (y 3) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  let R := min (1 - e.s₂) (min (e.m₁ - 1) (1 / 2))
  have hR : 0 < R := by dsimp [R]; exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hb : ρ < 1 - e.s₂ ∧ ρ < e.m₁ - 1 ∧ ρ < 1 / 2 := by
    simpa only [R, lt_min_iff] using hρR
  have hall (k : Fin 4) (hk : k = 2 ∨ k = 3) :
      PoleAt ((![(P.h0 / P.n0 : ℝ), P.h0 / P.n0, 0, -AlgebraicData.b2 P] : Fin 4 → ℝ) k) 1 (y k) := by
    apply poleAt_of_reflected_residue hρ (one_reflected_holo hy k hk hb.1 hb.2.1 hb.2.2)
    · simpa only [Complex.ofReal_one] using hy.mark_one k
    · simpa only [Complex.ofReal_one] using hy.mark_one k
  have h2 := hall 2 (Or.inl rfl)
  have h3 := hall 3 (Or.inr rfl)
  change PoleAt 0 1 (y 2) at h2
  change PoleAt (-AlgebraicData.b2 P) 1 (y 3) at h3
  exact ⟨h2, by simpa only [AlgebraicData.b2, neg_div] using h3⟩

#print axioms one_spectator_poles

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
