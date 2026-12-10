module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.BranchSum

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def qScalar (p : Tuple) (t k z : ℂ) : ℂ :=
  z^p.n - dotProduct (fun c : Fin p.n => z^c.val)
    ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))

theorem inverse_last_diagonal {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    (Y ξ)⁻¹ 3 3 = qScalar p t k ξ := by
  have hv := kernel_dual_row hp hD ξ
  have hbase : dualRow t k (coefficients p t k ξ) ξ 0 ξ = Pi.single 3 ((2 * Real.pi * Complex.I : ℂ)⁻¹) := by
    rw [dualRow_at_base, coefficient_pairing hp hD ξ (show 0 < p.n from hp.1)]
    funext i
    fin_cases i <;> simp
  have ha := congrFun (inverse_row_of_row_value hp hD hY hv hξ hbase) 3
  change -((2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∫ s in Icc (0 : ℝ) 1, dualDensity t k (coefficients p t k ξ) ξ 0 s * (s : ℂ)^(p.n-1)) =
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (Y ξ)⁻¹ 3 3 at ha
  rw [dualDensity_moment hp, coefficient_pairing hp hD ξ (show p.n-1 < p.n by have hn := hp.1; omega), zero_mul, add_zero] at ha
  have hn : p.n-1+1=p.n := by have hh := hp.1; omega
  rw [hn] at ha
  have hpow : ξ*ξ^(p.n-1) = ξ^p.n := by rw [← pow_succ']; congr 1 <;> omega
  rw [hpow] at ha
  have hpN : polynomialPairing t k (coefficients p t k ξ) p.n =
      dotProduct (fun c : Fin p.n => ξ^c.val)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n)) := by
    change dotProduct ((fun c : Fin p.n => ξ^c.val) ᵥ* (A p t k)⁻¹)
      (fun r : Fin p.n => entry p t k r p.n) = _
    exact (dotProduct_mulVec _ _ _).symm
  rw [hpN] at ha
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp at ha
  unfold qScalar
  linear_combination -ha

theorem continuousAt_qScalar (p : Tuple) (t k ξ : ℂ) : ContinuousAt (qScalar p t k) ξ := by
  unfold qScalar dotProduct
  apply ContinuousAt.sub (continuousAt_id.pow p.n)
  apply tendsto_finsetSum Finset.univ
  intro c hc
  exact (continuousAt_id.pow c.val).mul continuousAt_const

theorem qScalar_one (p : Tuple) (t k : ℂ) :
    qScalar p t k 1 = 1 - dotProduct (fun _ : Fin p.n => (1 : ℂ))
      ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n)) := by
  unfold qScalar
  simp only [one_pow]

#print axioms inverse_last_diagonal
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

