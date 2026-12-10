module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.TimeRow

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix Set Filter Topology

theorem timeRow_third_eq_timeScalar (p : Tuple) (t k z : ℂ) :
    timeRow p t k z 2 = timeScalar p t k z := by
  have hx : timeCoefficients p t k =
      -((fun c : Fin p.n => betaMoment p c) ᵥ* (A p t k)⁻¹) := by
    unfold timeCoefficients solveMoments
    have hf : (fun c : Fin p.n => -betaMoment p c) = -(fun c : Fin p.n => betaMoment p c) := rfl
    rw [hf, Matrix.neg_vecMul]
  have ht : timeRow p t k z 2 = 1 + polynomialCauchy t k (timeCoefficients p t k) z := by
    simp [timeRow, fullRow, constantRow, polynomialRow]
  rw [ht]
  change 1 + dotProduct (timeCoefficients p t k)
    (fun r : Fin p.n => rowCauchy p t k ((r : ℤ) - p.g) z) = _
  rw [hx, neg_dotProduct]
  rfl

theorem solution_third_row {p : Tuple} (hp : p.Adm) {t k : ℂ}
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) : Y z 2 2 = timeScalar p t k z := by
  have hh := congrFun (rows_equal hp hD (hY 2) (isRow_timeRow hp hD) z hz) 2
  exact hh.trans (timeRow_third_eq_timeScalar p t k z)

theorem step_T_eq {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.T) Move.T.place (𝓝 c) ∧
      ‖D (Move.T.step p) t k‖ = Move.factor p Move.T * ‖c‖ * ‖D p t k‖ :=
  T_endpoint_of_formula hp hm hD (fun _ hz => solution_third_row hp hY hD hz)

#print axioms step_T_eq
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
