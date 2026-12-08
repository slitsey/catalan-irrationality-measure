module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.LogBound

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set Filter MeasureTheory
open CatalanCore.Decay.ComplexEnergy

/-- A compactly carried positive measure has the quantitative centered logarithmic
potential bound needed for the escape expansion. -/
theorem centered_potential_decay (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) {z : ℂ} (hz : max (2*R) 1 ≤ ‖z‖) :
    |potC μ z - μ.real univ * Real.log ‖z‖| ≤ (2*R*μ.real univ)/‖z‖ := by
  let f : ℂ → ℝ := fun s => Real.log ‖z-s‖-Real.log ‖z‖
  have hb : ∀ᵐ s ∂μ, ‖f s‖ ≤ 2*R/‖z‖ := by
    filter_upwards [hμ] with s hs
    exact centered_kernel_decay hR hz hs
  have hfm : AEStronglyMeasurable f μ := (by dsimp [f]; fun_prop : Measurable f).aestronglyMeasurable
  have hfi : Integrable f μ := Integrable.of_bound hfm (2*R/‖z‖) hb
  have hlog : Integrable (fun s : ℂ => Real.log ‖z-s‖) μ := by
    have hh := hfi.add (integrable_const (Real.log ‖z‖))
    convert hh using 1
    funext s
    dsimp [f]
    ring
  have he : ∫ s, f s ∂μ = potC μ z - μ.real univ*Real.log ‖z‖ := by
    dsimp [f]
    rw [integral_sub hlog (integrable_const _)]
    simp only [potC, integral_const, smul_eq_mul]
  have h := norm_integral_le_of_norm_le_const hb
  rw [he, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

noncomputable def neutralGap (μ ν : Measure ℂ) (L : ℝ) (z : ℂ) : ℝ :=
  2*Real.pi*|z.im|+2*potC ν z-2*potC μ z-2*L

/-- Neutrality cancels the logarithmic term, with an explicit O(1/|z|) bound. -/
theorem neutral_expansion (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (hν : ∀ᵐ s ∂ν, ‖s‖ ≤ R)
    (hm : μ.real univ = ν.real univ) (L : ℝ) :
    ∃ r > 0, ∃ A ≥ 0, ∀ z : ℂ, 0 ≤ z.im → r ≤ ‖z‖ →
      |neutralGap μ ν L z-(2*Real.pi*z.im-2*L)| ≤ A/‖z‖ := by
  let A := 4*R*(μ.real univ+ν.real univ)
  refine ⟨max (2*R) 1, lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) (le_max_right _ _), A, ?_, ?_⟩
  · dsimp [A]
    positivity
  · intro z hi hz
    have hμb := centered_potential_decay μ hR hμ hz
    have hνb := centered_potential_decay ν hR hν hz
    have he : neutralGap μ ν L z-(2*Real.pi*z.im-2*L) =
        2*((potC ν z-ν.real univ*Real.log ‖z‖)-(potC μ z-μ.real univ*Real.log ‖z‖)) := by
      dsimp [neutralGap]
      rw [abs_of_nonneg hi, hm]
      ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
    have hb := abs_sub (potC ν z-ν.real univ*Real.log ‖z‖) (potC μ z-μ.real univ*Real.log ‖z‖)
    calc
      _ ≤ 2*((2*R*ν.real univ)/‖z‖+(2*R*μ.real univ)/‖z‖) := by linarith
      _ = A/‖z‖ := by dsimp [A]; ring

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
