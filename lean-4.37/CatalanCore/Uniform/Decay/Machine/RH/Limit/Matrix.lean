module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Quotient

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator NNReal

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Constant linear combinations of normalized matrix rows are row solutions. -/
theorem matrix_rowCombination {ι : Type} {c : Cover ι} {m : ℕ} {T : Transition c m}
    {H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hH : ∀ r, T.IsRow (Pi.single r 1) (fun i z => H i z r)) (v : Fin m → ℂ) :
    T.IsRow v (fun i z => v ᵥ* H i z) := by
  have hsum : ∀ i z, v ᵥ* H i z = ∑ r : Fin m, v r • H i z r :=
    fun i z => Matrix.vecMul_eq_sum _ _
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp_rw [hsum]
    exact DifferentiableOn.fun_sum fun r _ => ((hH r).holo i).const_smul (v r)
  · intro i j z hz
    have hrel : H i z * T.Q i j z = H j z := by
      ext r s
      exact congrFun ((hH r).rel i j z hz) s
    rw [Matrix.vecMul_vecMul, hrel]
  · simp_rw [hsum]
    have hs : Tendsto (fun z : ℂ => ∑ r : Fin m, v r • H c.top z r) (cobounded ℂ)
        (𝓝 (∑ r : Fin m, v r • Pi.single r (1 : ℂ))) :=
      tendsto_finsetSum Finset.univ fun r _ => tendsto_const_nhds.smul (hH r).infty
    have hid : ∑ r : Fin m, v r • Pi.single r (1 : ℂ) = v := by
      ext s
      simp [Pi.single_apply]
    rwa [hid] at hs

/-- Uniqueness of vanishing rows makes every normalized matrix solution invertible. -/
theorem matrix_isUnit {ι : Type} {c : Cover ι} {m : ℕ} {T : Transition c m}
    (h0 : ∀ h, T.IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0)
    {H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hH : ∀ r, T.IsRow (Pi.single r 1) (fun i z => H i z r)) :
    ∀ i, ∀ z ∈ c.U i, IsUnit (H i z) := by
  intro i z hz
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro v w hvw
  change v ᵥ* H i z = w ᵥ* H i z at hvw
  have hrow := matrix_rowCombination hH (v - w)
  have hz0 : (v - w) ᵥ* H i z = 0 := by rw [Matrix.sub_vecMul, hvw, sub_self]
  exact sub_eq_zero.mp (row_infty_zero_of_zero h0 hrow hz hz0)

/-- Entrywise bounds control the operator norm. -/
theorem matrix_norm_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {D : ℝ}
    (hD : 0 ≤ D) (hA : ∀ r s, ‖A r s‖ ≤ D) : ‖A‖ ≤ (m : ℝ) * D := by
  have hb : ‖A‖₊ ≤ (m : ℝ≥0) * Real.toNNReal D := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro r _
    calc
      _ ≤ ∑ s : Fin m, Real.toNNReal D := by
        apply Finset.sum_le_sum
        intro s _
        exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal D hD] using hA r s)
      _ = (m : ℝ≥0) * Real.toNNReal D := by simp
  simpa [Real.coe_toNNReal D hD] using (NNReal.coe_le_coe.mpr hb)

/-- Matrix inversion is continuous at every invertible complex matrix. -/
theorem matrix_inv_continuousAt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsUnit A) :
    ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℂ → _) A := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mp hA
  apply continuousAt_matrix_inv
  exact hu ▸ NormedRing.inverse_continuousAt u

/-- A sequence converging to an invertible matrix has bounded inverse operator norms. -/
theorem matrix_inverse_eventually_bounded {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hA : Tendsto A atTop (𝓝 B)) (hB : IsUnit B) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖(A n)⁻¹‖ ≤ C := by
  have hinv := (matrix_inv_continuousAt hB).tendsto.comp hA
  let D : ℝ := ∑ r : Fin m, ∑ s : Fin m, (‖B⁻¹ r s‖ + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : ∀ᶠ n in atTop, ∀ r s, ‖(A n)⁻¹ r s‖ ≤ D := by
    rw [Filter.eventually_all]
    intro r
    rw [Filter.eventually_all]
    intro s
    have hentry := (hinv.apply_nhds r |>.apply_nhds s).norm
    filter_upwards [hentry.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    have hle : ‖B⁻¹ r s‖ + 1 ≤ D := by
      calc
        _ ≤ ∑ t : Fin m, (‖B⁻¹ r t‖ + 1) :=
          Finset.single_le_sum (fun t _ => by positivity) (Finset.mem_univ s)
        _ ≤ D := by
          dsimp [D]
          exact Finset.single_le_sum (f := fun t : Fin m => ∑ s : Fin m, (‖B⁻¹ t s‖ + 1))
            (fun t _ => by positivity) (Finset.mem_univ r)
    exact hn.le.trans hle
  exact ⟨(m : ℝ) * D, he.mono fun n hn => matrix_norm_le hD hn⟩

#print axioms matrix_isUnit
#print axioms matrix_inverse_eventually_bounded

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof



