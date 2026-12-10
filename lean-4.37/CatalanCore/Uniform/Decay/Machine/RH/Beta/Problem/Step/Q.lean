module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.InverseLast
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.DifferenceDeterminant

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix Filter Topology Set

theorem step_q_eq {p : Tuple} (hp : p.Adm) (hm : (Move.q.step p).Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.q) Move.q.place (𝓝 c) ∧
      ‖D (Move.q.step p) t k‖ = Move.factor p Move.q * ‖c‖ * ‖D p t k‖ := by
  refine ⟨Kernel.qScalar p t k 1, ?_, ?_⟩
  · have ht := (Kernel.continuousAt_qScalar p t k 1).tendsto.mono_left
      (inf_le_left : (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) ≤ 𝓝 1)
    apply ht.congr'
    change ∀ᶠ z : ℂ in (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
      Kernel.qScalar p t k z = (Y z)⁻¹ 3 3
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => (Kernel.inverse_last_diagonal hp hD hY hz).symm)
  · rw [determinant_q_norm_identity hp hm hD, Kernel.qScalar_one]
    simp only [Move.factor,one_mul]
    exact mul_comm _ _

#print axioms step_q_eq
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
