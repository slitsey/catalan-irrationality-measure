module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.TailData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

theorem physicalTail_germ {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (t k : ℂ) (o : Offset P) (a : Fin 2)
    {x : ℝ} (hx0 : x ≠ 0) (hxInv : ‖(x : ℂ)⁻¹‖ ≤ A.S / 8) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalTail A j t k o a z = H z) ∧
      (z.im < 0 → physicalTail A j t k o a z +
        physicalDiagonal C j ((offset P o).n : ℤ) z (a.castLE (by decide)) *
          exteriorJump (Beta.tuple P j o) t k x z a = H z) := by
  have hxAbs : |x|⁻¹ ≤ A.S / 8 := by
    simpa only [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv] using hxInv
  have hsource := fun s hs => A.source (t := s) hs
  have hraw : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → twoTails (chartDensity C j o a) (A.S / 4) (positiveWeight t k a) (-1 / 2) z = G z) ∧
      (z.im < 0 → twoTails (chartDensity C j o a) (A.S / 4) (positiveWeight t k a) (-1 / 2) z +
        2 * Real.pi * I * exteriorWeight t k x a * z⁻¹ ^ 2 * chartDensity C j o a z⁻¹ = G z) := by
    by_cases hx : x < 0
    · have hxT : (-x)⁻¹ < A.S / 4 := by
        rw [abs_of_neg hx] at hxAbs
        linarith [A.S_pos]
      simpa only [exteriorWeight, if_pos hx] using twoTails_negative_germ
        (show 0 ≤ A.S / 4 by linarith [A.S_pos]) isOpen_ball hsource
        (A.density_analytic_half hj o a) (A.reflected_analytic_half hj o a)
        (A.reflected_lipschitz hj o a) hx hxT (positiveWeight t k a) (-1 / 2)
    · have hxP : 0 < x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)
      have hxT : x⁻¹ < A.S / 4 := by
        rw [abs_of_pos hxP] at hxAbs
        linarith [A.S_pos]
      simpa only [exteriorWeight, if_neg hx] using twoTails_positive_germ
        (show 0 ≤ A.S / 4 by linarith [A.S_pos]) isOpen_ball hsource
        (A.density_analytic_half hj o a) (A.reflected_analytic_half hj o a)
        (A.density_lipschitz hj o a) hxP hxT (positiveWeight t k a) (-1 / 2)
  obtain ⟨G, hG, hrel⟩ := hraw
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hxB : (x : ℂ)⁻¹ ∈ ball (0 : ℂ) A.S := by
    simp only [mem_ball, dist_zero_right]
    linarith [A.S_pos]
  have hi : ContinuousAt (fun z : ℂ => z⁻¹) (x : ℂ) := continuousAt_id.inv₀ hxC
  have hInv := hi.tendsto.eventually (isOpen_ball.mem_nhds hxB)
  refine ⟨fun z => rowPhase C j a * G z, analyticAt_const.mul hG, ?_⟩
  filter_upwards [hInv, eventually_ne_nhds hxC] with z hzB hz0
  have hzS : ‖z⁻¹‖ ≤ A.S := by
    have hn : ‖z⁻¹‖ < A.S := by simpa only [mem_ball, dist_zero_right] using hzB
    exact hn.le
  have hphys := density_physical_relation A j o a hz0 hzS
  constructor
  · intro him
    dsimp only [physicalTail]
    rw [(hrel z).1 him]
  · intro him
    have hh := (hrel z).2 him
    dsimp only [physicalTail, exteriorJump]
    linear_combination rowPhase C j a * hh - 2 * Real.pi * I * exteriorWeight t k x a * hphys

#print axioms physicalTail_germ

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
