module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.BetaCauchy

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def timeInverseCoefficients (p : Tuple) (t k ξ : ℂ) : Fin p.n → ℂ :=
  solveMoments p t k (fun c => -betaCauchy p c ξ)
noncomputable def timeInverseScalar (p : Tuple) (t k ξ : ℂ) : ℂ :=
  1 + dotProduct (fun c : Fin p.n => betaCauchy p c ξ)
    ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s))

theorem betaMoment_eq_constantMoment (p : Tuple) (c : ℕ) : Step.betaMoment p c = constantMoment p c := by
  have hf : Step.betaMonomial p c = (fun s : ℝ => constantDensity p s * (s : ℂ)^c) := by
    funext s
    simp only [Step.betaMonomial,constantDensity,pow_add,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  unfold Step.betaMoment constantMoment
  rw [hf]

theorem timeInverse_pairing {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0) (ξ : ℂ)
    {c : ℕ} (hc : c < p.n) : polynomialPairing t k (timeInverseCoefficients p t k ξ) c = -betaCauchy p c ξ := by
  have hh := congrFun (solveMoments_pairing hD (fun c : Fin p.n => -betaCauchy p c ξ)) ⟨c,hc⟩
  exact hh

theorem timeInverse_dual_row {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    IsRow p t k (dualNormalization t k (timeInverseCoefficients p t k ξ) ξ 1)
      (dualRow t k (timeInverseCoefficients p t k ξ) ξ 1) := by
  apply isRow_dualRow hp
  intro c hc
  rw [dualDensity_moment hp, timeInverse_pairing hD ξ (by omega),
    timeInverse_pairing hD ξ (by omega), one_mul, ← betaMoment_eq_constantMoment,
    betaCauchy_recurrence p c hξ]
  ring

theorem inverse_third_diagonal {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    (Y ξ)⁻¹ 2 2 = timeInverseScalar p t k ξ := by
  have hv := timeInverse_dual_row hp hD hξ
  have hbase : dualRow t k (timeInverseCoefficients p t k ξ) ξ 1 ξ = Pi.single 2 1 := by
    rw [dualRow_at_base, timeInverse_pairing hD ξ (show 0 < p.n from hp.1), betaCauchy_zero]
    have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
    funext i
    fin_cases i <;> simp <;> field_simp <;> simp [Complex.I_sq] <;> ring
  have ha := congrFun (inverse_row_of_row_value hp hD hY hv hξ hbase) 2
  change 1-massPairing t k (timeInverseCoefficients p t k ξ) = (1 : ℂ) * (Y ξ)⁻¹ 2 2 at ha
  rw [one_mul] at ha
  have hx : timeInverseCoefficients p t k ξ =
      -((fun c : Fin p.n => betaCauchy p c ξ) ᵥ* (A p t k)⁻¹) := by
    unfold timeInverseCoefficients solveMoments
    have hf : (fun c : Fin p.n => -betaCauchy p c ξ) = -(fun c : Fin p.n => betaCauchy p c ξ) := rfl
    rw [hf,Matrix.neg_vecMul]
  have hm : massPairing t k (timeInverseCoefficients p t k ξ) =
      -dotProduct (fun c : Fin p.n => betaCauchy p c ξ)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s)) := by
    change dotProduct (timeInverseCoefficients p t k ξ)
      (fun r : Fin p.n => ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s) = _
    rw [hx,neg_dotProduct,← dotProduct_mulVec]
  rw [hm,sub_neg_eq_add] at ha
  exact ha.symm

theorem tendsto_timeInverseScalar {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm) (t k : ℂ) :
    Tendsto (timeInverseScalar p t k) (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (1 - dotProduct (fun c : Fin p.n => Step.betaMoment (Move.T₁.step p) c)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s)))) := by
  let u : Fin p.n → ℂ := (A p t k)⁻¹ *ᵥ (fun r : Fin p.n => ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s)
  have ht := (tendsto_finsetSum Finset.univ (fun (c : Fin p.n) _ =>
    (tendsto_betaCauchy_T₁ hp hm c).mul_const (u c))).const_add 1
  have he : 1 + (∑ c : Fin p.n, -Step.betaMoment (Move.T₁.step p) c * u c) =
      1 - dotProduct (fun c : Fin p.n => Step.betaMoment (Move.T₁.step p) c) u := by
    simp only [neg_mul,Finset.sum_neg_distrib,dotProduct]
    ring
  rw [he] at ht
  exact ht

#print axioms inverse_third_diagonal
#print axioms tendsto_timeInverseScalar
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

