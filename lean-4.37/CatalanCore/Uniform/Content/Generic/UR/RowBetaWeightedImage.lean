module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPolynomialWindows
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSaturation

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset CatalanMeasure.Parametric

noncomputable section

variable {K : Type*} [Field K] [NeZero (2 : K)]

def betaSignedSumS (P : Parameters) (N : ℕ) (c : Fin (P.n N) → K) : K[X] :=
  ∑ r, C (c r) * betaSignedS K P N r

def betaSignedSumU (P : Parameters) (N : ℕ) (c : Fin (P.n N) → K) : K[X] :=
  ∑ r, C (c r) * betaSignedU K P N r

/-- The exact row image after the two common factors in the
digit–jet calculation. The contact polynomial may be replaced by
any representative through degree L−1. -/
theorem betaWeightedImage (P : Parameters) (N s : ℕ) (hg : 2*P.g N < P.n N)
    (φ W D Ψ : K[X]) (hW : W.coeff 0 ≠ 0) (hD : D.coeff 0 ≠ 0)
    (hdW : W.natDegree = s) (hdD : D.natDegree = P.h N)
    (hΨ : X^(P.L N) ∣ W*φ - Ψ)
    (hrow : ∀ r : Fin (P.n N), X^(P.L N) ∣
      X*betaSignedS K P N r - φ*betaSignedU K P N r)
    (F G : K[X]) :
    (∃ c : Fin (P.n N) → K, F = X*(D*W)*betaSignedSumS P N c ∧ G = D*betaSignedSumU P N c) ↔
      (∀ j ∉ Finset.Ico (P.A N+1) (P.H N+1+s), F.coeff j = 0) ∧
      (∀ j ∉ Finset.Ico (P.A N+1) (P.H N), G.coeff j = 0) ∧
      D*W ∣ F ∧ D ∣ G ∧ X^(P.L N) ∣ F-Ψ*G := by
  classical
  have hD0 : D ≠ 0 := by intro h; simp [h] at hD
  have hW0 : W ≠ 0 := by intro h; simp [h] at hW
  have hconst : (D*W).coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero, eval_mul] using mul_ne_zero hD hW
  have hdeg : (D*W).natDegree = P.h N+s := by rw [natDegree_mul hD0 hW0,hdW,hdD]
  have he (S U : K[X]) :
      X*(D*W)*S-Ψ*(D*U) = (D*W)*(X*S-φ*U)+D*(W*φ-Ψ)*U := by ring
  have harr (c : Fin (P.n N) → K) :
      X^(P.L N) ∣ X*betaSignedSumS P N c-φ*betaSignedSumU P N c := by
    have e : X*betaSignedSumS P N c-φ*betaSignedSumU P N c =
        ∑ r, C (c r)*(X*betaSignedS K P N r-φ*betaSignedU K P N r) := by
      simp only [betaSignedSumS, betaSignedSumU, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [e]
    exact Finset.dvd_sum (fun r _ => dvd_mul_of_dvd_right (hrow r) _)
  constructor
  · rintro ⟨c,rfl,rfl⟩
    have hs (j : ℕ) (hj : j ∉ Finset.Ico (P.A N) (P.C N)) :
        (betaSignedSumS P N c).coeff j = 0 := by
      simp only [betaSignedSumS, finsetSum_coeff, coeff_C_mul]
      exact Finset.sum_eq_zero (fun r _ => by rw [betaSignedS_support P hg r.isLt hj,mul_zero])
    have hu (j : ℕ) (hj : j ∉ Finset.Ico (P.A N+1) (P.C N)) :
        (betaSignedSumU P N c).coeff j = 0 := by
      simp only [betaSignedSumU, finsetSum_coeff, coeff_C_mul]
      exact Finset.sum_eq_zero (fun r _ => by rw [betaSignedU_support P hg r.isLt hj,mul_zero])
    have s₀ := betaWindowSupport_add_factor (c := 1) hdeg.le hs
    have u₀ := betaWindowSupport_add_factor (c := 0) hdD.le hu
    refine ⟨?_, ?_, ?_, dvd_mul_right _ _, ?_⟩
    · simpa [pow_one, Parameters.H, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using s₀
    · simpa [pow_zero, one_mul, Parameters.H] using u₀
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [he]
      exact dvd_add (dvd_mul_of_dvd_right (harr c) _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hΨ _) _)
  · rintro ⟨hF,hG,hFD,⟨U,rfl⟩,hc⟩
    obtain ⟨F',hFD⟩ := hFD
    have hF' : X ∣ F' := by
      rw [← pow_one (X : K[X])]
      apply betaXpow_dvd_of_mul hconst
      rw [← hFD, X_pow_dvd_iff]
      intro j hj
      exact hF j (fun he' => by have := (mem_Ico.mp he').1; omega)
    obtain ⟨S,hS⟩ := hF'
    have hF' : F = X*(D*W)*S := by rw [hFD,hS]; ring
    rw [hF',he] at hc
    have hdv : X^(P.L N) ∣ (D*W)*(X*S-φ*U) := (dvd_add_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hΨ _) _)).mp hc
    have hcont := betaXpow_dvd_of_mul hconst hdv
    have hss : ∀ j ∉ Finset.Ico (P.A N) (P.C N), S.coeff j = 0 := by
      apply betaWindowSupport_remove_factor (c := 1) hconst hdeg
      simpa [← hF', Parameters.H, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hF
    have huu : ∀ j ∉ Finset.Ico (P.A N+1) (P.C N), U.coeff j = 0 := by
      apply betaWindowSupport_remove_factor (c := 0) hD hdD
      simpa [Parameters.H] using hG
    let X₀ : BetaFreeIndex P N → K := Sum.elim (fun i => U.coeff i.val) (fun i => S.coeff i.val)
    obtain ⟨c,hc'⟩ := (betaFreeRowMap_bijective P N hg φ hrow).2 X₀
    have hs' (j : ℕ) (hj : j ∉ Finset.Ico (P.A N) (P.C N)) :
        (betaSignedSumS P N c).coeff j = 0 := by
      simp only [betaSignedSumS, finsetSum_coeff, coeff_C_mul]
      exact Finset.sum_eq_zero (fun r _ => by rw [betaSignedS_support P hg r.isLt hj,mul_zero])
    have hu' (j : ℕ) (hj : j ∉ Finset.Ico (P.A N+1) (P.C N)) :
        (betaSignedSumU P N c).coeff j = 0 := by
      simp only [betaSignedSumU, finsetSum_coeff, coeff_C_mul]
      exact Finset.sum_eq_zero (fun r _ => by rw [betaSignedU_support P hg r.isLt hj,mul_zero])
    have eS : (fun i : ↥(Finset.Ico (P.L N-1) (P.C N)) => (betaSignedSumS P N c).coeff i.val) =
        (fun i => S.coeff i.val) := by
      funext i
      simpa [betaSignedSumS, betaFreeRowMap, betaFreeRow, finsetSum_coeff, X₀] using congrFun hc' (.inr i)
    have eU : (fun i : ↥(Finset.Ico (P.A N+1) (P.C N)) => (betaSignedSumU P N c).coeff i.val) =
        (fun i => U.coeff i.val) := by
      funext i
      simpa [betaSignedSumU, betaFreeRowMap, betaFreeRow, finsetSum_coeff, X₀] using congrFun hc' (.inl i)
    obtain ⟨hU₀,hS₀⟩ := betaFreeCoordinates_unique _ _ _ φ S U hss huu hcont
    obtain ⟨hU₁,hS₁⟩ := betaFreeCoordinates_unique _ _ _ φ
      (betaSignedSumS P N c) (betaSignedSumU P N c) hs' hu' (harr c)
    simp only [eU,eS] at hU₁ hS₁
    exact ⟨c, by rw [hF', hS₀.trans hS₁.symm], by rw [hU₀.trans hU₁.symm]⟩

end

end CatalanCore.Uniform.Content.Generic.UR
