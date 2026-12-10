module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneConverse
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneCompact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneSpectators
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGeometryBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGeometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneBasicBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- Assemble the full marked chart from an exact family and uniform normalized errors. -/
theorem one_local_of_errors {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    {ρ : ℝ} (hρ : 0 < ρ) (hρq : ρ ≤ 1 / 4) (hL : ρ < 1 - C.s₂) (hR : ρ < C.m₁ - 1)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat) (start : ℕ)
    (hF : ∀ j ≥ start, ∀ t k : ℂ, ∀ o : Offset P,
      OneFrame (ball (1 : ℂ) ρ) (Beta.tuple P j o) t k (F j t k o))
    (he : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 →
      ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) → ∀ o z, z ∈ ball (1 : ℂ) ρ → z.im ≠ 0 →
        ‖normalizedFrame P C D F j t k o z - oneModel (gapPhase C j) z‖ ≤ ε ∧
        ‖(normalizedFrame P C D F j t k o z)⁻¹ - (oneModel (gapPhase C j) z)⁻¹‖ ≤ ε) :
    Nonempty (Local P C δ D (ball (1 : ℂ) ρ)) := by
  have hnot := one_ball_not_cobounded ρ
  have hreg := one_ball_regular (one_radius_lt_one C.toEnds hL)
  have havoid {K : Set ℂ} (hKU : K ⊆ ball (1 : ℂ) ρ \ marked C) :
      ∀ z ∈ K, z ≠ 1 ∧ z ≠ -1 := by
    intro z hz
    constructor
    · intro hh
      apply (hKU hz).2
      simp [hh, marked]
    · intro hh
      apply hreg.1
      simpa [hh] using (hKU hz).1
  refine ⟨{
    open_set := isOpen_ball
    F := F
    M := fun κ _ _ _ z => oneModel κ z
    start := start
    unit := ?_
    holomorphic := ?_
    exact := ?_
    converse := ?_
    marked_bound := ?_
    model_unit := ?_
    model_holo := ?_
    model_type := ?_
    model_bounded := ?_
    model_continuous := ?_
    normalization := fun h => (hnot h).elim
    model_normalization := fun h => (hnot h).elim
    limit := ?_
    inverse_limit := ?_
  }⟩
  · intro j hj t ht k hk o z hz him
    exact (hF j hj t k o).unit z hz him
  · intro j hj t ht k hk o
    exact (hF j hj t k o).holo
  · intro j hj t ht k hk V hV hVU o v hv
    exact (hF j hj t k o).quotient hV hVU hv
  · intro j hj t ht k hk V hV hVU o h hh
    exact (hF j hj t k o).multiply hV hVU hh
  · constructor
    · intro p hp
      fin_cases p
      · exact False.elim (hreg.2 (by simpa using hp))
      · refine ⟨ρ, hρ, (by simp), 5, by norm_num, ?_⟩
        filter_upwards [he 1 zero_lt_one] with j hj
        intro t ht k hk o z hz0 hzρ him
        have hzU : z ∈ ball (1 : ℂ) ρ := by simpa [mem_ball, dist_eq_norm] using hzρ
        have hzN : ‖z - 1‖ ≤ 1 / 4 := by
          have hh : ‖z - 1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hzU
          exact hh.le.trans hρq
        let N := normalizedFrame P C D F j t k o z
        let M := oneModel (gapPhase C j) z
        have herr : ‖N - M‖ ≤ 1 ∧ ‖N⁻¹ - M⁻¹‖ ≤ 1 := hj t ht k hk o z hzU him
        have hMN : ‖M‖ ≤ 4 := (oneModel_norm_le (gapPhase_norm C j) z).trans
          (by rw [max_eq_left (one_disc_geometry hzN).2.2.2.2.1]; norm_num)
        have hNN : ‖N‖ ≤ 5 := by
          have hh : ‖N‖ ≤ ‖N - M‖ + ‖M‖ := by simpa only [sub_add_cancel] using norm_add_le (N - M) M
          linarith
        have hspec : ‖M⁻¹ 2‖ ≤ 1 ∧ ‖M⁻¹ 3‖ ≤ 1 := oneModel_inverse_last_rows (gapPhase_norm C j) him
        have hrows (r : Fin 4) (hr : ‖M⁻¹ r‖ ≤ 1) : ‖N⁻¹ r‖ ≤ 5 := by
          have hb : ‖N⁻¹ r - M⁻¹ r‖ ≤ 1 := by
            exact (matrix_row_norm_le (N⁻¹ - M⁻¹) r).trans herr.2
          have hh : ‖N⁻¹ r‖ ≤ ‖N⁻¹ r - M⁻¹ r‖ + ‖M⁻¹ r‖ := by
            simpa only [sub_add_cancel] using norm_add_le (N⁻¹ r - M⁻¹ r) (M⁻¹ r)
          linarith
        simpa using And.intro hNN (And.intro (hrows 2 hspec.1) (hrows 3 hspec.2))
    · exact fun h => (hnot h).elim
  · intro κ t hκ ht o parity z hz him
    exact oneModel_unit (Weights.ne_zero_of_norm_eq_one hκ) him
  · intro κ t hκ ht o parity
    exact (oneModel_holo κ).mono (fun _ hz => hz.2)
  · intro κ t hκ ht o parity r
    exact one_model_row C.toEnds P o parity hκ t hL hR ((offset P o).n : ℤ) r
  · intro K hK hKU
    obtain ⟨S, hS, hb⟩ := oneModel_compact_bounded hK (havoid hKU)
    exact ⟨S, hS, fun κ t hκ ht o parity z hz him => hb κ hκ z hz⟩
  · intro K hK hKU κ t hκ ht ε hε
    have hc := oneModel_compact_continuity hK (havoid hKU) (Weights.ne_zero_of_norm_eq_one hκ) hε
    have hfst : Tendsto (fun p : ℂ × ℂ => p.1)
        (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}] (κ, t)) (𝓝 κ) :=
      (continuous_fst.tendsto (κ, t)).mono_left inf_le_left
    filter_upwards [hfst.eventually hc] with p hp o parity z hz him
    exact hp z hz
  · intro K hK hKU ε hε
    filter_upwards [he ε hε] with j hj t ht k hk o z hz him
    exact (hj t ht k hk o z (hKU hz).1 him).1
  · intro K hK hKU ε hε
    filter_upwards [he ε hε] with j hj t ht k hk o z hz him
    exact (hj t ht k hk o z (hKU hz).1 him).2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
