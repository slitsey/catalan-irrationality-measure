module

public import CatalanCore.GNV.GRawCore
public import CatalanMeasure.Parametric.FilterDigitReduction

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Finset CatalanMeasure.Parametric
open OAI.InternalCatalan (centralCoeffKernel palindromicRatResidue centralCoeff_reduced_residue rational_residue_mul rational_residue_sum palindromicRatResidue_mul palindromicRatResidue_intCast palindromicRatResidue_int_sum palindromicRatResidue_sum oddPrimeWeight palindromicTransitionMatrix palindromicReversedTransitionMatrix)

variable {p : ℕ} [hp : Fact p.Prime]

theorem res_kernel (hp2 : p ≠ 2) (d : ℤ) :
    ((centralCoeffKernel d).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p (centralCoeffKernel d) =
        if 0 ≤ d ∧ d % 2 = 0 then cbar p (d.toNat / 2) else 0 := by
  unfold centralCoeffKernel
  split_ifs with h
  · have := centralCoeff_reduced_residue hp2 (d.toNat / 2)
    exact ⟨this.1, this.2⟩
  · refine ⟨by simp, ?_⟩
    simp [palindromicRatResidue]

theorem res_four_kernel (hp2 : p ≠ 2) (d : ℤ) :
    (((4 : ℚ) * centralCoeffKernel d).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p ((4 : ℚ) * centralCoeffKernel d) =
        4 * (if 0 ≤ d ∧ d % 2 = 0 then cbar p (d.toNat / 2) else 0) := by
  have hk := res_kernel (p := p) hp2 d
  have h4 : ((((4 : ℤ) : ℚ)).den : ZMod p) ≠ 0 := by simp
  have hm := rational_residue_mul (a := ((4 : ℤ) : ℚ)) h4 hk.1
  refine ⟨by simpa using hm.1, ?_⟩
  have : palindromicRatResidue p ((4 : ℚ) * centralCoeffKernel d) =
      palindromicRatResidue p (((4 : ℤ) : ℚ)) * palindromicRatResidue p (centralCoeffKernel d) := by
    simpa using palindromicRatResidue_mul h4 hk.1
  rw [this, hk.2, palindromicRatResidue_intCast]
  simp

theorem reindex_kernel (c : ℕ → ZMod p) (B j : ℕ) (hc : ∀ t, B ≤ t → c t = 0) :
    ∑ t ∈ range B, c t * (if 0 ≤ (t : ℤ) - (j : ℤ) ∧ ((t : ℤ) - (j : ℤ)) % 2 = 0 then
        cbar p (((t : ℤ) - (j : ℤ)).toNat / 2) else 0) =
      ∑ b ∈ range B, c (j + 2 * b) * cbar p b := by
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ => j + 2 * b) ?_ ?_ ?_ ?_
  · intro b hb hne
    have : c (j + 2 * b) ≠ 0 := left_ne_zero_of_mul hne
    apply Finset.mem_range.mpr
    by_contra h
    exact this (hc _ (by omega))
  · intro a _ _ b _ _ h
    omega
  · intro t ht hne
    have hcond : 0 ≤ (t : ℤ) - (j : ℤ) ∧ ((t : ℤ) - (j : ℤ)) % 2 = 0 := by
      by_contra h
      exact hne (by rw [ite_eq_right h, mul_zero])
    refine ⟨(((t : ℤ) - (j : ℤ)).toNat) / 2, ?_, ?_, ?_⟩
    · have := Finset.mem_range.mp ht
      apply Finset.mem_range.mpr
      omega
    · rw [ite_eq_left hcond] at hne
      have e : j + 2 * (((t : ℤ) - (j : ℤ)).toNat / 2) = t := by omega
      rw [e]
      exact hne
    · omega
  · intro b _ _
    have hcond : 0 ≤ ((j + 2 * b : ℕ) : ℤ) - (j : ℤ) ∧ (((j + 2 * b : ℕ) : ℤ) - (j : ℤ)) % 2 = 0 := by
      push_cast; omega
    rw [ite_eq_left hcond]
    congr 2
    omega

/-- Residue of the raw displacement coefficient as a central-coefficient pairing. -/
theorem raw_res (P : Parameters) (hP : Admissible P) (hp2 : p ≠ 2) {N : ℕ} (hN : 0 < N)
    (r j : ℕ) :
    palindromicRatResidue p (rawCatalanCoeffRat P N r j) =
      4 * gam p ((rowP P N r).map (Int.castRingHom (ZMod p))).coeff j (P.H N) := by
  unfold rawCatalanCoeffRat
  have hs := palindromicRatResidue_int_sum (p := p) (range (P.H N))
    (fun i => (rowP P N r).coeff i)
    (fun i => (4 : ℚ) * centralCoeffKernel ((i : ℤ) - (j : ℤ)))
    (fun i _ => (res_four_kernel hp2 _).1)
  rw [hs.2]
  have hc : ∀ t, P.H N ≤ t → (((rowP P N r).coeff t : ℤ) : ZMod p) = 0 := by
    intro t ht
    rw [rowP_coeff_eq_zero_of_ge hP hN ht]; simp
  have e1 : ∑ i ∈ range (P.H N), (((rowP P N r).coeff i : ℤ) : ZMod p) *
        palindromicRatResidue p ((4 : ℚ) * centralCoeffKernel ((i : ℤ) - (j : ℤ))) =
      4 * ∑ i ∈ range (P.H N), (((rowP P N r).coeff i : ℤ) : ZMod p) *
        (if 0 ≤ (i : ℤ) - (j : ℤ) ∧ ((i : ℤ) - (j : ℤ)) % 2 = 0 then
          cbar p (((i : ℤ) - (j : ℤ)).toNat / 2) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(res_four_kernel hp2 _).2]
    ring
  rw [e1, reindex_kernel (fun t => (((rowP P N r).coeff t : ℤ) : ZMod p)) (P.H N) j hc]
  unfold gam
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Polynomial.coeff_map]
  rfl

end CatalanCore.GNV
