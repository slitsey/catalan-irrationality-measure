module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.ExteriorBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Phase
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- An arbitrarily small exponential loss makes the physical exterior columns uniformly bounded. -/
theorem exterior_physical_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L : ℝ} {D : Lenses} (X : Charts P C δ D) (hX : ChartBounds X θ L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R > (1 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) → ∀ o : Offset P,
      ∀ Y : ℂ → Mat, Beta.IsSol (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k Y →
      ∀ z : ℂ, R < ‖z‖ → z.im ≠ 0 → ∀ a : Fin 4,
      ‖z ^ (Beta.tuple P j o).n * Y z a 3‖ ≤
        A * Real.exp (((P.n0 : ℝ) * (C.l 3 - C.l a) + ε) * j) := by
  classical
  let i := X.cover.top
  have hlarge : X.large i ∈ cobounded ℂ := Filter.mem_of_superset X.V_top
    (fun z hz => X.subordinate i (subset_closure (X.V_subset i hz)))
  obtain ⟨r, hr, hrU, A, hA, hAb⟩ := (X.chart i).marked_bound.2 hlarge
  obtain ⟨B0, hB⟩ := hX
  let B := max B0 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hn0 : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  have hevent : ∀ᶠ z : ℂ in cobounded ℂ,
      z ∈ X.V i ∧ r⁻¹ < ‖z‖ ∧ (phase C 3 z).re + Real.log ‖z‖ < C.l 3 + ε / P.n0 := by
    filter_upwards [X.V_top, (tendsto_norm_cobounded_atTop : Tendsto (norm : ℂ → ℝ) _ _).eventually_gt_atTop r⁻¹,
      (phase_three_infty C).eventually (gt_mem_nhds (show C.l 3 < C.l 3 + ε / P.n0 by linarith [div_pos hε hn0]))]
      with z hz hzR hzp
    exact ⟨hz, hzR, hzp⟩
  obtain ⟨S, _, hS⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hevent
  let R := max 2 (S + 1)
  have hR : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨R, hR, B * A, mul_pos hBpos hA, ?_⟩
  filter_upwards [hB, hAb, eventually_ge_atTop (X.chart i).start] with j hjB hjA hjs
  intro φ hφ k hk o Y hY z hzR hzim a
  have hzS : S ≤ ‖z‖ := by have := le_max_right 2 (S+1); dsimp [R] at hzR; linarith
  obtain ⟨hzV, hzr, hphase⟩ := hS hzS
  have ht : ‖Complex.exp (φ * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  let F := (X.chart i).F j (Complex.exp (φ * Complex.I)) k o z
  let H := outerConstant C j * Y z * F⁻¹
  let E := normalizedFrame P C D (X.chart i).F j (Complex.exp (φ * Complex.I)) k o z
  have hF : IsUnit F := (X.chart i).unit j hjs _ ht k hk o z (hrU z hzr) hzim
  have hH : ‖H‖ ≤ B := ((hjB φ hφ k hk o).2 Y hY i z hzV hzim).2.1.trans (le_max_left _ _)
  have hE : ‖E * inftyPowers P o z‖ ≤ A := (hjA _ ht k hk o z hzr hzim).1
  have hnorm : ‖outerConstant C j * Y z * lensMatrix P D j (Complex.exp (φ * Complex.I)) k o z *
      (outer C j z)⁻¹ * inftyPowers P o z‖ ≤ B * A := by
    have hprod : H * E = outerConstant C j * Y z * lensMatrix P D j (Complex.exp (φ * Complex.I)) k o z * (outer C j z)⁻¹ := normalized_product _ _ _ _ _ hF
    rw [← hprod, Matrix.mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul hH hE (norm_nonneg _) hBpos.le)
  have hz : z ≠ 0 := by intro hh; simp [hh] at hzR; linarith
  have hb := exterior_entry_bound C D j (Complex.exp (φ * Complex.I)) k o z hz (Y z) a hnorm
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (mul_pos hBpos hA).le
  apply Real.exp_le_exp.mpr
  have hh : (P.n0 : ℝ) * ((phase C 3 z).re + Real.log ‖z‖ - C.l a) ≤
      (P.n0 : ℝ) * (C.l 3 - C.l a) + ε := by
    have he := mul_le_mul_of_nonneg_left hphase.le hn0.le
    simp only [mul_add, mul_div_cancel₀ _ (ne_of_gt hn0)] at he
    linarith
  have := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  convert this using 1 <;> push_cast <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
