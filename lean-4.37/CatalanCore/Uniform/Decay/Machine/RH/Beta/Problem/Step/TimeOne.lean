module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.InverseTime
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.DeterminantOne

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Matrix Set Filter Topology

theorem step_T₁_eq {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm)
    {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.T₁) Move.T₁.place (𝓝 c) ∧
      ‖D (Move.T₁.step p) t k‖ = Move.factor p Move.T₁ * ‖c‖ * ‖D p t k‖ := by
  let c : ℂ := 1 - dotProduct (fun j : Fin p.n => betaMoment (Move.T₁.step p) j)
    ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s))
  refine ⟨c, ?_, ?_⟩
  · have ht := Kernel.tendsto_timeInverseScalar hp hm t k
    apply ht.congr'
    change ∀ᶠ z : ℂ in (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
      Kernel.timeInverseScalar p t k z = (Y z)⁻¹ 2 2
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => (Kernel.inverse_third_diagonal hp hD hY hz).symm)
  · have hd := congrArg norm (determinant_T₁_identity hp hm hD)
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hd
    have hc : ‖D (Move.T₁.step p) t k‖ = ‖D p t k‖ * ‖c‖ := by
      simpa only [c,rowMassIntegral] using hd
    rw [hc]
    simp only [Move.factor,one_mul]
    exact mul_comm _ _

#print axioms step_T₁_eq
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
