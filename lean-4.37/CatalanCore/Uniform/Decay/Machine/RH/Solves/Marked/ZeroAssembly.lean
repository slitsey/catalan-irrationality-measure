module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroShear
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroConverse
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModelType
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- Assemble an exact zero frame with a uniformly vanishing scalar correction. -/
theorem zero_local_of_scalar {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hcb : ρ < -C.cb) (hs : ρ < C.s₁)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat) (s : ℕ → Offset P → ℂ → ℂ)
    (start : ℕ)
    (hF : ∀ j ≥ start, ∀ t k : ℂ, ∀ o : Offset P,
      ZeroFrame (ball (0 : ℂ) ρ) (Beta.tuple P j o) t k (F j t k o))
    (hN : ∀ j ≥ start, ∀ t k : ℂ, ∀ o z, z ∈ ball (0 : ℂ) ρ → z.im ≠ 0 →
      normalizedFrame P C D F j t k o z = zeroModel (gapPhase C j) z + single 2 3 (s j o z))
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ o z,
      z ∈ ball (0 : ℂ) ρ → z.im ≠ 0 → ‖s j o z‖ ≤ ε) :
    Nonempty (Local P C δ D (ball (0 : ℂ) ρ)) := by
  have hnot := zero_ball_not_cobounded ρ
  refine ⟨{
    open_set := isOpen_ball
    F := F
    M := fun κ _ _ _ z => zeroModel κ z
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
      · refine ⟨ρ, hρ, (by simp), 2, by norm_num, ?_⟩
        filter_upwards [hsmall (1 / 4) (by norm_num), eventually_ge_atTop start] with j hjS hj
        intro t ht k hk o z hz0 hzρ him
        have hzU : z ∈ ball (0 : ℂ) ρ := by simpa using hzρ
        change ‖normalizedFrame P C D F j t k o z‖ ≤ 2 ∧ _
        rw [hN j hj t k o z hzU him]
        have hb := zero_model_shear_norms (gapPhase_norm C j) z (s j o z)
        have hsc := hjS o z hzU him
        simpa using (show ‖zeroModel (gapPhase C j) z + single 2 3 (s j o z)‖ ≤ 2 ∧
          ‖(zeroModel (gapPhase C j) z + single 2 3 (s j o z))⁻¹‖ ≤ 2 from
          ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      · have hh : (1 : ℝ) < ρ := by simpa using hp
        linarith
    · exact fun h => (hnot h).elim
  · intro κ t hκ ht o parity z hz him
    exact zeroModel_unit (Weights.ne_zero_of_norm_eq_one hκ) z
  · intro κ t hκ ht o parity
    exact (zeroModel_holo κ).mono (fun _ hz => hz.2)
  · intro κ t hκ ht o parity r
    exact zero_model_row C.toEnds P o parity (Weights.ne_zero_of_norm_eq_one hκ) t hcb hs
      ((offset P o).n : ℤ) r
  · intro K hK hKU
    refine ⟨1, zero_lt_one, ?_⟩
    intro κ t hκ ht o parity z hz him
    exact ⟨(zeroModel_norms hκ z).1.le, (zeroModel_norms hκ z).2.le⟩
  · intro K hK hKU κ t hκ ht ε hε
    have hcont := zeroModel_uniform_continuity (Weights.ne_zero_of_norm_eq_one hκ) hε
    have hfst : Tendsto (fun p : ℂ × ℂ => p.1)
        (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}] (κ, t)) (𝓝 κ) :=
      (continuous_fst.tendsto (κ, t)).mono_left inf_le_left
    filter_upwards [hfst.eventually hcont, self_mem_nhdsWithin] with p hp hpunit
    intro o parity z hz him
    exact hp (Weights.ne_zero_of_norm_eq_one hpunit.1) z
  · intro K hK hKU ε hε
    filter_upwards [hsmall (ε / 4) (by linarith), eventually_ge_atTop start] with j hjS hj
    intro t ht k hk o z hz him
    have hzU := (hKU hz).1
    change ‖normalizedFrame P C D F j t k o z - zeroModel (gapPhase C j) z‖ ≤ ε
    rw [hN j hj t k o z hzU him]
    have hb := (zero_model_shear_errors (gapPhase_norm C j) z (s j o z)).1
    have hsc := hjS o z hzU him
    linarith
  · intro K hK hKU ε hε
    filter_upwards [hsmall (ε / 4) (by linarith), eventually_ge_atTop start] with j hjS hj
    intro t ht k hk o z hz him
    have hzU := (hKU hz).1
    change ‖(normalizedFrame P C D F j t k o z)⁻¹ - (zeroModel (gapPhase C j) z)⁻¹‖ ≤ ε
    rw [hN j hj t k o z hzU him]
    have hb := (zero_model_shear_errors (gapPhase_norm C j) z (s j o z)).2
    have hsc := hjS o z hzU him
    linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
