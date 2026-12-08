module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Log

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open MeasureTheory Set
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy
open CatalanCore.Zeta5.Energy
open scoped BigOperators

/-- Conditional positivity of -log gives convexity of its energy on charges
of fixed mass. No equality of the two spatial densities is assumed. -/
theorem average_energy_le (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R C C' : ℝ} (hμ : Tame μ R C) (hν : Tame ν R C')
    (hm : μ.real univ = ν.real univ) :
    -energyC (ENNReal.ofReal (1/2 : ℝ) • (μ+ν)) ≤ (-energyC μ-energyC ν)/2 := by
  classical
  let m : Fin 2 → Measure ℂ := ![μ,ν]
  let s : Fin 2 → ℝ := ![1,-1]
  haveI : ∀ i, IsFiniteMeasure (m i) := by intro i; fin_cases i <;> dsimp [m] <;> infer_instance
  have ht (i : Fin 2) : ∃ A, Tame (m i) R A := by
    fin_cases i
    · exact ⟨C,hμ⟩
    · exact ⟨C',hν⟩
  have hint (i j : Fin 2) : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖)
      ((m i).prod (m j)) := by
    obtain ⟨A,hA⟩ := ht i
    obtain ⟨B,hB⟩ := ht j
    exact hA.integrable_prod hB
  have hE := CatalanCore.Tools.neutral_log_energy_nonneg (m := m) (s := s)
    (fun i => (ht i).choose_spec.supp)
    (by simp only [Fin.sum_univ_two,m,s,Matrix.cons_val_zero,Matrix.cons_val_one,
          Matrix.cons_val_fin_one,one_mul,neg_mul,neg_one_mul]; linarith)
    hint (fun i j => ae_ne_of_noAtoms_right (ht j).choose_spec.noAtom)
  have hμμ : Integrable Energy.logKernel (μ.prod μ) := hμ.integrable_prod hμ
  have hμν : Integrable Energy.logKernel (μ.prod ν) := hμ.integrable_prod hν
  have hνμ : Integrable Energy.logKernel (ν.prod μ) := hν.integrable_prod hμ
  have hνν : Integrable Energy.logKernel (ν.prod ν) := hν.integrable_prod hν
  have hp00 : pairInt m (fun z w => Real.log ‖z-w‖) 0 0 = energyC μ := by
    unfold pairInt
    change (∫ p : ℂ × ℂ, Energy.logKernel p ∂μ.prod μ) = energyC μ
    rw [integral_prod _ hμμ]
    rfl
  have hp11 : pairInt m (fun z w => Real.log ‖z-w‖) 1 1 = energyC ν := by
    unfold pairInt
    change (∫ p : ℂ × ℂ, Energy.logKernel p ∂ν.prod ν) = energyC ν
    rw [integral_prod _ hνν]
    rfl
  have hp01 : pairInt m (fun z w => Real.log ‖z-w‖) 0 1 = ∫ z, potC ν z ∂μ := by
    unfold pairInt
    change (∫ p : ℂ × ℂ, Energy.logKernel p ∂μ.prod ν) = ∫ z, potC ν z ∂μ
    rw [integral_prod _ hμν]
    rfl
  have hp10 : pairInt m (fun z w => Real.log ‖z-w‖) 1 0 = ∫ z, potC ν z ∂μ := by
    rw [pairInt_swap' m 0 1,hp01]
  simp only [energy,Fin.sum_univ_two,hp00,hp01,hp10,hp11,s,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hE
  have hlogμ (z : ℂ) : Integrable (fun w => Real.log ‖z-w‖) μ :=
    (hμ.intg z).congr (Filter.Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev])
  have hlogν (z : ℂ) : Integrable (fun w => Real.log ‖z-w‖) ν :=
    (hν.intg z).congr (Filter.Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev])
  have hpot (z : ℂ) : potC (ENNReal.ofReal (1/2 : ℝ) • (μ+ν)) z =
      (1/2 : ℝ)*(potC μ z+potC ν z) := by
    simp only [potC,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2),
      smul_eq_mul,integral_add_measure (hlogμ z) (hlogν z)]
  have havg : energyC (ENNReal.ofReal (1/2 : ℝ) • (μ+ν)) =
      (energyC μ+energyC ν+2*(∫ z, potC ν z ∂μ))/4 := by
    unfold energyC
    simp_rw [hpot]
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2),smul_eq_mul,
      integral_const_mul,
      integral_add_measure (f := fun z => potC μ z+potC ν z)
        ((Energy.pot_integrable_right hμμ).add (Energy.pot_integrable_right hμν))
        ((Energy.pot_integrable_right hνμ).add (Energy.pot_integrable_right hνν)),
      integral_add (Energy.pot_integrable_right hμμ) (Energy.pot_integrable_right hμν),
      integral_add (Energy.pot_integrable_right hνμ) (Energy.pot_integrable_right hνν),
      ← Energy.mixed_swap hμν]
    ring
  rw [havg]
  linarith

#print axioms average_energy_le
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy

