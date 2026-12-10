module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Determinant

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix Set Filter Topology

noncomputable def timeScalar (p : Tuple) (t k z : ℂ) : ℂ :=
  1 - dotProduct ((fun c : Fin p.n => betaMoment p c) ᵥ* (A p t k)⁻¹)
    (fun r : Fin p.n => rowCauchy p t k ((r : ℤ) - p.g) z)

theorem determinant_T_timeScalar {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    {t k : ℂ} (hD : D p t k ≠ 0) :
    D (Move.T.step p) t k = D p t k * timeScalar p t k 0 := by
  rw [determinant_T_identity hp hm hD]
  unfold timeScalar
  rw [dotProduct_mulVec]

theorem continuousAt_timeScalar_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) :
    ContinuousAt (timeScalar p t k) 0 := by
  unfold timeScalar dotProduct
  apply ContinuousAt.sub continuousAt_const
  apply tendsto_finsetSum Finset.univ
  intro r hr
  exact continuousAt_const.mul
    (analyticAt_rowCauchy_real hp t k ((r : ℤ) - p.g) (by omega) (by omega)
      (x := 0) (by norm_num)).continuousAt

theorem T_endpoint_of_formula {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    {t k : ℂ} (hD : D p t k ≠ 0) {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hformula : ∀ z : ℂ, z.im ≠ 0 → Y z 2 2 = timeScalar p t k z) :
    ∃ c : ℂ, Tendsto (Move.value p Y Move.T) Move.T.place (𝓝 c) ∧
      ‖D (Move.T.step p) t k‖ = Move.factor p Move.T * ‖c‖ * ‖D p t k‖ := by
  refine ⟨timeScalar p t k 0, ?_, ?_⟩
  · have hh := (continuousAt_timeScalar_zero hp t k).tendsto.mono_left
      (inf_le_left : (𝓝 (0 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) ≤ 𝓝 0)
    apply hh.congr'
    change ∀ᶠ z : ℂ in (𝓝 0 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), timeScalar p t k z = Y z 2 2
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => (hformula z hz).symm)
  · rw [determinant_T_timeScalar hp hm hD, norm_mul]
    simp only [Move.factor, one_mul]
    exact mul_comm _ _

#print axioms T_endpoint_of_formula
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step


