module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Cauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Bounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix MeasureTheory
open scoped Matrix.Norms.Operator

theorem zero_permutation_squared : zeroLower 1 * zeroLower 1 = 1 := by
  simpa [zeroLower, zeroLowerInverse] using (zeroLower_mul_inverse (by norm_num : (1 : ℂ) ≠ 0)).1

/-- The exact raw jump in a zero disc is one fixed permutation and one terminating column shear. -/
theorem zero_raw_jump (p : Beta.Tuple) (t k : ℂ) {x : ℝ} (hx : -1 < x) (hx1 : x < 1) (z : ℂ) :
    Beta.jump p t k x z = zeroLower 1 *
      triangular 0 0 (if x < 0 then 0 else z ^ p.b * (1 - z) ^ p.q) 0 0 := by
  have hneg : ¬x < -1 := not_lt_of_ge hx.le
  by_cases hx0 : x < 0 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Beta.jump, hneg, hx0, hx1, zeroLower, triangular, Matrix.mul_apply, Fin.sum_univ_succ]

noncomputable def zeroRaw (f : ℝ → ℂ) (z : ℂ) : Mat :=
  triangular 0 0 (primitive f z) 0 0 * zeroModel 1 z

theorem zeroRaw_unit (f : ℝ → ℂ) (z : ℂ) : IsUnit (zeroRaw f z) :=
  (triangular_unit _ _ _ _ _).mul (zeroModel_unit (by norm_num : (1 : ℂ) ≠ 0) z)

theorem zeroRaw_holo {f : ℝ → ℂ} (hf : Integrable f) :
    DifferentiableOn ℂ (zeroRaw f) {z | z.im ≠ 0} := by
  intro z hz
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have hc := (primitive_holo hf).analyticAt (hopen.mem_nhds hz)
  have hP := (zeroModel_holo 1).analyticAt (hopen.mem_nhds hz)
  have hT : AnalyticAt ℂ (fun w => triangular 0 0 (primitive f w) 0 0) z :=
    triangular_analytic analyticAt_const analyticAt_const hc analyticAt_const analyticAt_const
  exact (hT.mul hP).differentiableAt.differentiableWithinAt

/-- Exact continuation of the raw frame through either side of zero. -/
theorem zeroRaw_germ {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀) (p : Beta.Tuple) (t k : ℂ)
    {x : ℝ} (hx : -1 < x) (hx1 : x < 1)
    (hq : AnalyticAt ℂ (fun z : ℂ => if x < 0 then 0 else z ^ p.b * (1 - z) ^ p.q) (x : ℂ))
    (hmatch : ∀ᶠ s : ℝ in 𝓝 x, f₀ s = if x < 0 then 0 else (s : ℂ) ^ p.b * (1 - (s : ℂ)) ^ p.q) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G (x : ℂ) ∧ IsUnit (G x) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → zeroRaw f₀ z = G z) ∧
      (z.im < 0 → zeroRaw f₀ z * Beta.jump p t k x z = G z) := by
  obtain ⟨c, hc, hrel⟩ := primitive_jump hf₀ hq hmatch
  refine ⟨fun z => triangular 0 0 (c z) 0 0,
    triangular_analytic analyticAt_const analyticAt_const hc analyticAt_const analyticAt_const,
    triangular_unit _ _ _ _ _, Eventually.of_forall ?_⟩
  intro z
  constructor
  · intro him
    simp only [zeroRaw, zeroModel, if_pos him.le, Matrix.mul_one]
    rw [(hrel z).1 him]
  · intro him
    rw [zeroRaw, zeroModel, if_neg (not_le_of_gt him), zero_raw_jump p t k hx hx1]
    calc
      _ = triangular 0 0 (primitive f₀ z) 0 0 * (zeroLower 1 * zeroLower 1) *
          triangular 0 0 (if x < 0 then 0 else z ^ p.b * (1 - z) ^ p.q) 0 0 := by noncomm_ring
      _ = triangular 0 0 (primitive f₀ z) 0 0 *
          triangular 0 0 (if x < 0 then 0 else z ^ p.b * (1 - z) ^ p.q) 0 0 := by rw [zero_permutation_squared]; simp
      _ = triangular 0 0 (c z) 0 0 := by
        rw [triangular_mul]
        simpa using congrArg (fun v => triangular 0 0 v 0 0) ((hrel z).2 him)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
