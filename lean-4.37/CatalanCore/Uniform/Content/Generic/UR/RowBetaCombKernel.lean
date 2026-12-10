module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombPooledLift

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

private theorem betaCombCount_arithmetic {a b c x g k : ℕ}
    (h₁ : b-c ≤ x) (h₂ : a+x ≤ g) (h₃ : g ≤ k) : a+b ≤ k+c := by omega

private theorem betaComb_sum_cast_sub {I : Type*} [Fintype I] (a b : I → ℕ)
    (h : ∀ i, b i ≤ a i) :
    ((∑ i, (a i - b i) : ℕ) : ℤ) = ∑ i, ((a i : ℤ) - b i) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Int.ofNat_sub (h i)

set_option maxHeartbeats 500000 in
/-- The finite comb Euler count adds the pointwise kernels to the
section space of a constant coordinate subspace. -/
theorem betaCombPooled_bound {C J : Type*} [Fintype J]
    (M : Matrix (C ⊕ Fin 4) J K) (A : Fin p → Finset C)
    (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) (U : Submodule K (Fin 4 → K)) :
    let L := betaCombPooledOutput M
    let F := fun s => betaPooledLocalSpace M (A s)
    let W := fun s => (F s).map L
    (∑ s : Fin p, ((finrank K (F s) : ℤ)-finrank K (W s))) +
      (∑ j : Fin p, (finrank K (betaCombDegreeLayer U b j) : ℤ)) -
      (∑ s : Fin p, ((finrank K U : ℤ)-finrank K (betaCombAllow U (W s) s))) ≤
      (finrank K (betaPooledJetMatrix M A (fun j => p-b j) (betaCombJetWeight K b)).mulVecLin.ker : ℤ) := by
  classical
  let L := betaCombPooledOutput M
  let F := fun s => betaPooledLocalSpace M (A s)
  let W := fun s => (F s).map L
  let D := betaCombDegreeLayer (p:=p) U b
  let E : Fin p → (∀ i : Fin p, D i) →ₗ[K] U :=
    fun s => betaCombEvaluate D (betaCombResidue K s) LinearMap.id
  let sign : Fin p → U →ₗ[K] (Fin 4 → K) := fun s => (betaCombSign K s).comp U.subtype
  let allow := fun s : Fin p => (W s).comap (sign s)
  let X := (betaSectionConditions (V := (∀ i : Fin p, D i)) E allow).ker
  have hlift := betaCombPooledLift_count M A b hb U
  have hcount := betaCombLayerCount D (betaCombResidue K)
    (fun _ : Fin p => (LinearMap.id : U →ₗ[K] U)) allow
  let κ := finrank K (betaPooledJetMatrix M A (fun j => p-b j) (betaCombJetWeight K b)).mulVecLin.ker
  have hN : (∑ s : Fin p, (finrank K (F s)-finrank K (W s))) +
      (∑ j : Fin p, finrank K (D j)) ≤ κ +
        ∑ s : Fin p, (finrank K U-finrank K (allow s)) := by
    change (∑ j : Fin p, finrank K (D j)) - (∑ s : Fin p, (finrank K U-finrank K (allow s))) ≤ finrank K X at hcount
    exact betaCombCount_arithmetic hcount hlift le_rfl
  have hmap (s : Fin p) : finrank K (W s) ≤ finrank K (F s) := by
    have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker L (F s)
    change finrank K (F s) = finrank K (W s)+_ at h
    omega
  have hallow (s : Fin p) : finrank K (allow s) ≤ finrank K U := Submodule.finrank_le _
  have hZ : (((∑ s : Fin p, (finrank K (F s)-finrank K (W s))) +
      (∑ j : Fin p, finrank K (D j)) : ℕ) : ℤ) ≤
      ((κ + ∑ s : Fin p, (finrank K U-finrank K (allow s)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hN
  simp only [Nat.cast_add] at hZ
  rw [betaComb_sum_cast_sub _ _ hmap,betaComb_sum_cast_sub _ _ hallow,Nat.cast_sum] at hZ
  dsimp only
  change _ ≤ (κ : ℤ)
  exact sub_le_iff_le_add.mpr hZ

end

end CatalanCore.Uniform.Content.Generic.UR
