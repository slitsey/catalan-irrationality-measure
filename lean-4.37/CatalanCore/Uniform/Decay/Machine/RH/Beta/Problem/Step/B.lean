module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.ColumnDeterminant
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.ColumnShift

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Matrix Set Filter Topology

theorem lastCoefficients_dot (p : Tuple) (hp : p.Adm) (t k : ℂ) (u : Fin p.n → ℂ) :
    dotProduct (lastCoefficients p hp t k) u =
      -(2 * Real.pi * Complex.I) * ((A p t k)⁻¹ *ᵥ u) (lastIndex p hp) := by
  unfold lastCoefficients solveMoments
  rw [Matrix.single_vecMul, smul_dotProduct]
  rfl

theorem step_b_eq {p : Tuple} (hp : p.Adm) (hm : (Move.b.step p).Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.b) Move.b.place (𝓝 c) ∧
      ‖D (Move.b.step p) t k‖ = Move.factor p Move.b * ‖c‖ * ‖D p t k‖ := by
  let u : Fin p.n → ℂ := fun r => entry (Move.b.step p) t k r 0
  let c : ℂ := -((A p t k)⁻¹ *ᵥ u) (lastIndex p hp)
  have hc : (∑ r : Fin p.n, lastCoefficients p hp t k r *
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ * moment (Move.b.step p) t k ((r : ℤ) - p.g) 0)) = c := by
    have hu (r : Fin p.n) : moment (Move.b.step p) t k ((r : ℤ) - p.g) 0 = u r := by
      simp only [u, entry_eq_moment, Move.step]
    simp only [hu]
    calc
      _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ * dotProduct (lastCoefficients p hp t k) u := by
        unfold dotProduct
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = c := by
        rw [lastCoefficients_dot]
        dsimp only [c]
        have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        field_simp
        <;> ring
  refine ⟨c, ?_, ?_⟩
  · have ht := tendsto_finsetSum Finset.univ (fun (r : Fin p.n) _ =>
      (tendsto_columnCauchy_b_zero hp hm t k ((r : ℤ) - p.g) (by omega)
        (by have hr := r.isLt; omega)).const_mul (lastCoefficients p hp t k r))
    rw [hc] at ht
    apply ht.congr'
    change ∀ᶠ z : ℂ in (𝓝 (0 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
      (∑ r : Fin p.n, lastCoefficients p hp t k r * columnCauchy p t k ((r : ℤ) - p.g) z) = Y z 3 3
    rw [eventually_inf_principal]
    apply Eventually.of_forall
    intro z hz
    have hh := congrFun (solution_fourth_row hp hY hD hz) 3
    exact hh.symm
  · rw [determinant_b_norm_identity hp hD]
    simp only [Move.factor, one_mul, c, norm_neg]
    exact mul_comm _ _

#print axioms step_b_eq
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
