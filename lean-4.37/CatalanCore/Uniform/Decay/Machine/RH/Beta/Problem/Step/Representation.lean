module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.RowLinearity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.NormalizedRow

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix Set Filter Topology Bornology MeasureTheory

noncomputable def normalizedSolutionRow (p : Tuple) (t k : ℂ) (a : Fin 4 → ℂ) : ℂ → Fin 4 → ℂ :=
  fullRow p t k (a 0 / 2^p.n) (a 1 / 2) (a 2)
    (solveFullMoments p t k (a 0 / 2^p.n) (a 1 / 2) (a 2) (a 3))

theorem isRow_normalizedSolutionRow {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (a : Fin 4 → ℂ) : IsRow p t k a (normalizedSolutionRow p t k a) := by
  have ha : ![(a 0 / (2 : ℂ)^p.n) * 2^p.n, (a 1 / 2) * 2, a 2, a 3] = a := by
    funext i
    fin_cases i
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))
    · exact div_mul_cancel₀ _ (by norm_num)
    · rfl
    · rfl
  have hh := isRow_fullRow_normalized hp hD (a 0 / 2^p.n) (a 1 / 2) (a 2) (a 3)
  rw [ha] at hh
  exact hh

theorem solution_row_formula {p : Tuple} (hp : p.Adm) {t k : ℂ}
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0)
    (r : Fin 4) {z : ℂ} (hz : z.im ≠ 0) :
    Y z r = normalizedSolutionRow p t k (Pi.single r 1) z :=
  rows_equal hp hD (hY r) (isRow_normalizedSolutionRow hp hD _) z hz

theorem fullRow_last_next_limit {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (u v w : ℂ) :
    Tendsto (fun z : ℂ => z ^ (p.n+1) *
      fullRow p t k u v w (solveFullMoments p t k u v w 0) z 3)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (-(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (∫ s in Icc (0 : ℝ) 1,
          fullDensity p t k u v w (solveFullMoments p t k u v w 0) s * (s : ℂ)^p.n))) := by
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hm (c : ℕ) (hc : c < p.n) : (∫ s in Icc (0 : ℝ) 1,
      fullDensity p t k u v w (solveFullMoments p t k u v w 0) s * (s : ℂ)^c) = 0 := by
    have hh := fullDensity_solved_moment hp hD u v w 0 ⟨c,hc⟩
    simpa using hh
  have ht := tendsto_pow_mul_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_fullDensity hp t k u v w _) hs p.n hm
  have hh := (ht.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  simp only [mul_neg] at hh
  rw [neg_mul]
  apply hh.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [fullRow_last_cauchy hp t k u v w _ hz]
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp
  <;> ring

#print axioms fullRow_last_next_limit
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step

