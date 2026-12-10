module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Degree
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.B
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Q
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Time
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.TimeOne

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix Filter Topology

theorem step_eq_proof {p : Tuple} (hp : p.Adm) (m : Move) (hm : (m.step p).Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y m) m.place (𝓝 c) ∧
      ‖D (m.step p) t k‖ = Move.factor p m * ‖c‖ * ‖D p t k‖ := by
  cases m with
  | n => exact step_n_eq hp hY hD
  | ng => exact step_ng_eq hp hY hD
  | b => exact step_b_eq hp hm hY hD
  | q => exact step_q_eq hp hm hY hD
  | T => exact step_T_eq hp hm hY hD
  | T₁ => exact step_T₁_eq hp hm hY hD

#print axioms step_eq_proof
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
