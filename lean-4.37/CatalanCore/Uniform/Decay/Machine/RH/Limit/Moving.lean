module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Matrix
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Tail

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- A complex sequence has a convergent subsequence, or tends to infinity. -/
theorem subseq_or_cobounded (z : ℕ → ℂ) :
    (∃ (w : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 w)) ∨
      Tendsto z atTop (cobounded ℂ) := by
  classical
  by_cases hb : ∃ R : ℝ, ∃ᶠ n in atTop, z n ∈ closedBall (0 : ℂ) R
  · obtain ⟨R, hR⟩ := hb
    obtain ⟨w, _, φ, hφ, hw⟩ := tendsto_subseq_of_frequently_bounded
      (isBounded_closedBall (x := (0 : ℂ)) (r := R)) hR
    exact Or.inl ⟨w, φ, hφ, hw⟩
  · right
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply Filter.tendsto_atTop.mpr
    intro R
    have hn : ¬∃ᶠ n in atTop, z n ∈ closedBall (0 : ℂ) R := fun h => hb ⟨R, h⟩
    filter_upwards [not_frequently.mp hn] with n hn
    have hlt : R < ‖z n‖ := by simpa using hn
    exact hlt.le

/-- Uniformly bounded normalized holomorphic maps have their prescribed value
along every sequence of points escaping to infinity. -/
theorem tendsto_along_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hUt : U ∈ cobounded ℂ)
    {f : ℕ → ℂ → E} {a : E} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinfty : ∀ n, Tendsto (f n) (cobounded ℂ) (𝓝 a))
    (hbound : ∀ n z, z ∈ U → ‖f n z‖ ≤ A)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (cobounded ℂ)) :
    Tendsto (fun n => f n (z n)) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hdiff : ∀ n, Tendsto (fun w => f n w - a) (cobounded ℂ) (𝓝 0) := by
    intro n
    simpa using (hinfty n).sub_const a
  obtain ⟨R, he⟩ := uniformly_small_infty hUt (show 0 ≤ A + ‖a‖ by positivity)
    (fun n => (hf n).sub_const a) hdiff
    (fun n w hw => (norm_sub_le _ _).trans (add_le_add (hbound n w hw) le_rfl))
    tendsto_const_nhds hε
  filter_upwards [he, (tendsto_norm_cobounded_atTop.comp hz).eventually_ge_atTop R] with n hn hzn
  simpa using hn (z n) hzn

/-- A convergent subsequence of matrices with an invertible limit contradicts linearly growing
inverse norms. -/
theorem inverse_growth_contradiction {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℂ}
    (hlarge : ∀ n : ℕ, (n : ℝ) < ‖(A n)⁻¹‖) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {B : Matrix (Fin m) (Fin m) ℂ} (hconv : Tendsto (A ∘ φ) atTop (𝓝 B)) (hB : IsUnit B) : False := by
  obtain ⟨C, hC⟩ := matrix_inverse_eventually_bounded hconv hB
  have hindex : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n, hn, hbig⟩ := (hC.and (hindex.eventually_gt_atTop C)).exists
  have hg := hlarge (φ n)
  change ‖(A (φ n))⁻¹‖ ≤ C at hn
  linarith

#print axioms tendsto_along_infty

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

