module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.DegreeMoment
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.ColumnDeterminant

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Matrix Set Filter Topology Bornology

theorem norm_inverse_two_pi_I_mul (s : ℂ) :
    ‖-(2 * Real.pi * Complex.I : ℂ)⁻¹ * s‖ = ‖s‖ / (2 * Real.pi) := by
  have hK : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_neg, norm_inv, hK]
  ring

theorem norm_degree_factor (n : ℕ) (s : ℂ) :
    (2 * Real.pi * 2^n) * ‖-(2 * Real.pi * Complex.I : ℂ)⁻¹ * ((1 / (2 : ℂ)^n) * s)‖ = ‖s‖ := by
  rw [norm_inverse_two_pi_I_mul]
  simp only [norm_mul, norm_div, norm_pow, norm_one]
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem step_n_eq {p : Tuple} (hp : p.Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.n) Move.n.place (𝓝 c) ∧
      ‖D (Move.n.step p) t k‖ = Move.factor p Move.n * ‖c‖ * ‖D p t k‖ := by
  let S : ℂ := entry p t k p.n p.n - dotProduct (fun c : Fin p.n => entry p t k p.n c)
    ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))
  let c : ℂ := -(2 * Real.pi * Complex.I : ℂ)⁻¹ * ((1 / (2 : ℂ)^p.n) * S)
  have ht := fullRow_last_next_limit hp hD (1 / (2 : ℂ)^p.n) 0 0
  rw [solved_next_moment_n hp] at ht
  have hrow (z : ℂ) (hz : z.im ≠ 0) : Y z 0 =
      fullRow p t k (1 / (2 : ℂ)^p.n) 0 0
        (solveFullMoments p t k (1 / (2 : ℂ)^p.n) 0 0 0) z := by
    simpa [normalizedSolutionRow] using solution_row_formula hp hY hD 0 hz
  refine ⟨c, ?_, ?_⟩
  · apply ht.congr'
    change ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
      z^(p.n+1) * fullRow p t k (1 / (2 : ℂ)^p.n) 0 0
        (solveFullMoments p t k (1 / (2 : ℂ)^p.n) 0 0 0) z 3 = z * (z^p.n * Y z 0 3)
    rw [eventually_inf_principal]
    apply Eventually.of_forall
    intro z hz
    rw [hrow z hz, pow_succ]
    ring
  · have hd := congrArg norm (determinant_n_identity hD)
    rw [norm_mul] at hd
    change ‖D (Move.n.step p) t k‖ = (2 * Real.pi * 2^p.n) * ‖c‖ * ‖D p t k‖
    calc
      _ = ‖D p t k‖ * ‖S‖ := hd
      _ = _ := by rw [show (2 * Real.pi * 2^p.n) * ‖c‖ = ‖S‖ from norm_degree_factor p.n S]; ring

theorem norm_shifted_degree_factor (s : ℂ) :
    (4 * Real.pi) * ‖-(2 * Real.pi * Complex.I : ℂ)⁻¹ * ((1 / (2 : ℂ)) * s)‖ = ‖s‖ := by
  rw [norm_inverse_two_pi_I_mul]
  simp only [norm_mul, norm_div, norm_one]
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem step_ng_eq {p : Tuple} (hp : p.Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.ng) Move.ng.place (𝓝 c) ∧
      ‖D (Move.ng.step p) t k‖ = Move.factor p Move.ng * ‖c‖ * ‖D p t k‖ := by
  let S : ℂ := entry (Move.ng.step p) t k 0 p.n -
    dotProduct (fun c : Fin p.n => entry (Move.ng.step p) t k 0 c)
      ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))
  let c : ℂ := -(2 * Real.pi * Complex.I : ℂ)⁻¹ * ((1 / (2 : ℂ)) * S)
  have ht := fullRow_last_next_limit hp hD 0 (1 / (2 : ℂ)) 0
  rw [solved_next_moment_ng hp] at ht
  have hrow (z : ℂ) (hz : z.im ≠ 0) : Y z 1 =
      fullRow p t k 0 (1 / (2 : ℂ)) 0
        (solveFullMoments p t k 0 (1 / (2 : ℂ)) 0 0) z := by
    simpa [normalizedSolutionRow] using solution_row_formula hp hY hD 1 hz
  refine ⟨c, ?_, ?_⟩
  · apply ht.congr'
    change ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
      z^(p.n+1) * fullRow p t k 0 (1 / (2 : ℂ)) 0
        (solveFullMoments p t k 0 (1 / (2 : ℂ)) 0 0) z 3 = z * (z^p.n * Y z 1 3)
    rw [eventually_inf_principal]
    apply Eventually.of_forall
    intro z hz
    rw [hrow z hz, pow_succ]
    ring
  · have hd := congrArg norm (determinant_ng_identity hD)
    rw [norm_mul, norm_intUnit_cast, one_mul, norm_mul] at hd
    change ‖D (Move.ng.step p) t k‖ = (4 * Real.pi) * ‖c‖ * ‖D p t k‖
    calc
      _ = ‖D p t k‖ * ‖S‖ := hd
      _ = _ := by rw [show (4 * Real.pi) * ‖c‖ = ‖S‖ from norm_shifted_degree_factor S]; ring

#print axioms step_n_eq
#print axioms step_ng_eq
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
