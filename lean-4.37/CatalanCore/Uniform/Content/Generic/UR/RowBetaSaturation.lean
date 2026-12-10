module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSignedRows
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFreeCoordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset CatalanMeasure.Parametric

noncomputable section

abbrev BetaFreeIndex (P : Parameters) (N : ℕ) :=
  (↥(Finset.Ico (P.A N+1) (P.C N))) ⊕ (↥(Finset.Ico (P.L N-1) (P.C N)))

theorem betaFreeIndex_card (P : Parameters) (N : ℕ) (hg : 2*P.g N < P.n N) :
    Fintype.card (BetaFreeIndex P N) = P.n N := by
  simp only [BetaFreeIndex, Fintype.card_sum, Fintype.card_coe, Nat.card_Ico]
  unfold Parameters.A Parameters.C Parameters.L
  omega

theorem betaSignedS_support {K : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
    (P : Parameters) {N r j : ℕ} (hg : 2*P.g N < P.n N) (hr : r < P.n N)
    (hj : j ∉ Finset.Ico (P.A N) (P.C N)) : (betaSignedS K P N r).coeff j = 0 := by
  have hd := betaRowDistance_le hg hr
  have hC : CatalanMeasure.Parametric.rowDistance P N r < P.C N := betaRowDistance_lt_C hg hr
  unfold betaSignedS
  rw [coeff_reflect]
  apply coeff_eq_zero_of_natDegree_lt
  rw [Chebyshev.natDegree_T]
  change CatalanMeasure.Parametric.rowDistance P N r < revAt (P.C N-1) j
  by_cases hjC : j < P.C N
  · have hjA : j < P.A N := by
      by_contra! h
      exact hj (mem_Ico.mpr ⟨h,hjC⟩)
    rw [revAt_le (by omega : j ≤ P.C N-1)]
    unfold Parameters.A Parameters.C Parameters.L at *
    omega
  · rw [revAt_eq_self_of_lt (by omega : P.C N-1 < j)]
    omega

theorem betaSignedU_support {K : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
    (P : Parameters) {N r j : ℕ} (hg : 2*P.g N < P.n N) (hr : r < P.n N)
    (hj : j ∉ Finset.Ico (P.A N+1) (P.C N)) : (betaSignedU K P N r).coeff j = 0 := by
  have hd := betaRowDistance_le hg hr
  have hC : CatalanMeasure.Parametric.rowDistance P N r < P.C N := betaRowDistance_lt_C hg hr
  unfold betaSignedU
  by_cases hz : CatalanMeasure.Parametric.rowOffset P N r = 0
  · simp [hz]
  have hp : 0 < CatalanMeasure.Parametric.rowDistance P N r := by unfold CatalanMeasure.Parametric.rowDistance; omega
  rw [coeff_reflect]
  apply coeff_eq_zero_of_natDegree_lt
  rw [Chebyshev.natDegree_U, sub_add_cancel]
  change CatalanMeasure.Parametric.rowDistance P N r - 1 < revAt (P.C N-1) j
  by_cases hjC : j < P.C N
  · have hjA : j < P.A N+1 := by
      by_contra! h
      exact hj (mem_Ico.mpr ⟨h,hjC⟩)
    rw [revAt_le (by omega : j ≤ P.C N-1)]
    unfold Parameters.A Parameters.C Parameters.L at *
    omega
  · rw [revAt_eq_self_of_lt (by omega : P.C N-1 < j)]
    omega

def betaFreeRow {R : Type*} [CommRing R] (P : Parameters) (N r : ℕ)
    (j : BetaFreeIndex P N) : R :=
  match j with
  | .inl i => (betaSignedU R P N r).coeff i.val
  | .inr i => (betaSignedS R P N r).coeff i.val

noncomputable def betaFreeRowMap {K : Type*} [Field K] (P : Parameters) (N : ℕ) :
    (Fin (P.n N) → K) →ₗ[K] (BetaFreeIndex P N → K) where
  toFun c j := ∑ r, c r * betaFreeRow P N r j
  map_add' c d := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by ext j; simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The finite Páde free coordinates span all coordinates in the
contact lattice. The rows are the original signed Chebyshev rows. -/
theorem betaFreeRowMap_bijective {K : Type*} [Field K] [NeZero (2 : K)]
    (P : Parameters) (N : ℕ) (hg : 2*P.g N < P.n N) (φ : K[X])
    (hc : ∀ r : Fin (P.n N), X^(P.L N) ∣
      X * betaSignedS K P N r - φ * betaSignedU K P N r) :
    Function.Bijective (betaFreeRowMap (K := K) P N) := by
  have hdim : Module.finrank K (Fin (P.n N) → K) = Module.finrank K (BetaFreeIndex P N → K) := by
    simp [Module.finrank_pi_fintype, betaFreeIndex_card P N hg]
  suffices hi : Function.Injective (betaFreeRowMap (K := K) P N) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a hzero
  let S : K[X] := ∑ r : Fin (P.n N), C (a r) * betaSignedS K P N r
  let U : K[X] := ∑ r : Fin (P.n N), C (a r) * betaSignedU K P N r
  have hs' (j : ℕ) (hj : j ∉ Finset.Ico (P.A N) (P.C N)) : S.coeff j = 0 := by
    simp [S, finsetSum_coeff, coeff_C_mul, betaSignedS_support P hg (Fin.isLt _) hj]
  have hu' (j : ℕ) (hj : j ∉ Finset.Ico (P.A N+1) (P.C N)) : U.coeff j = 0 := by
    simp [U, finsetSum_coeff, coeff_C_mul, betaSignedU_support P hg (Fin.isLt _) hj]
  have he : X*S - φ*U = ∑ r : Fin (P.n N),
      C (a r) * (X * betaSignedS K P N r - φ * betaSignedU K P N r) := by
    simp only [S, U, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hc' : X^(P.L N) ∣ X*S - φ*U := by
    rw [he]
    exact Finset.dvd_sum (fun r _ => dvd_mul_of_dvd_right (hc r) _)
  have hzU : (fun i : ↥(Finset.Ico (P.A N+1) (P.C N)) => U.coeff i.val) = 0 := by
    funext i
    have h := congrFun hzero (Sum.inl i)
    simpa [betaFreeRowMap, betaFreeRow, U, finsetSum_coeff] using h
  have hzS : (fun i : ↥(Finset.Ico (P.L N-1) (P.C N)) => S.coeff i.val) = 0 := by
    funext i
    have h := congrFun hzero (Sum.inr i)
    simpa [betaFreeRowMap, betaFreeRow, S, finsetSum_coeff] using h
  obtain ⟨hu, hs⟩ := betaFreeCoordinates_unique (P.A N) (P.L N) (P.C N) φ S U hs' hu' hc'
  simp only [hzU, hzS] at hu hs
  have hp (I : Finset ℕ) : betaCoefficientsIn I (0 : I → K) = 0 := by
    simp [betaCoefficientsIn]
  have hu0 : U = 0 := by simpa [betaFreeU, hp] using hu
  have hz : (fun _ : ↥(Finset.Ico (P.A N) (P.L N-1)) => (0 : K)) = 0 := rfl
  have hs0 : S = 0 := by simpa [betaFreeS, betaFreeU, hz,hp] using hs
  exact betaSignedRows_independent P N a hs0 hu0

end

end CatalanCore.Uniform.Content.Generic.UR