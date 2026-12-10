module

public import CatalanCore.GNV.GDisplacement

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Finset CatalanMeasure.Parametric
open OAI.InternalCatalan (centralCoeffKernel palindromicRatResidue rational_residue_mul rational_residue_sum palindromicRatResidue_mul palindromicRatResidue_intCast palindromicRatResidue_int_sum palindromicRatResidue_sum oddPrimeWeight palindromicTransitionMatrix palindromicReversedTransitionMatrix)

variable {p : ℕ} [hp : Fact p.Prime]

/-- Lemma L, raw step (paper Steps 1 to 4). -/
theorem raw_block (P : Parameters) (hP : Admissible P) (hp2 : p ≠ 2) {r0 : ℕ} (hr : r0 < P.n0)
    (i ell : Fin p) (J : ℕ) :
    palindromicRatResidue p (rawCatalanCoeffRat P p (p * r0 + i.val) (p * J + ell.val)) =
      eps p * (palindromicTransitionMatrix p ell i *
          palindromicRatResidue p (rawCatalanCoeffRat P 1 r0 J) +
        palindromicReversedTransitionMatrix p ell i *
          palindromicRatResidue p (rawCatalanCoeffRat P 1 (r0 + 1) J)) := by
  rw [raw_res P hP hp2 hp.out.pos, raw_res P hP hp2 Nat.one_pos, raw_res P hP hp2 Nat.one_pos,
    H_scale P p]
  have hc : ∀ t, P.H 1 * p ≤ t →
      ((rowP P p (p * r0 + i.val)).map (Int.castRingHom (ZMod p))).coeff t = 0 := by
    intro t ht
    rw [Polynomial.coeff_map, rowP_coeff_eq_zero_of_ge hP hp.out.pos (by rw [H_scale P p]; exact ht)]
    simp
  have hQ : ∀ u, (X * (rowP P p (p * r0 + i.val)).map (Int.castRingHom (ZMod p)) *
        oddPrimeWeight p).coeff (p * (u + 1) + ell.val) =
      palindromicTransitionMatrix p ell i *
          ((rowP P 1 r0).map (Int.castRingHom (ZMod p))).coeff u +
        palindromicReversedTransitionMatrix p ell i *
          ((rowP P 1 (r0 + 1)).map (Int.castRingHom (ZMod p))).coeff u := by
    intro u
    have h := actual_P_extraction P hP hp2 hr i ell u
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    rw [mul_comm p (u + 1)]
    exact h
  rw [gam_extract hp2 _ _ _ _ _ (P.H 1) J ell.val hc hQ]
  ring

theorem filtered_expand (P : Parameters) (hp2 : p ≠ 2) (N r k : ℕ) :
    ((filteredCatalanCoeffRat P N r k).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p (filteredCatalanCoeffRat P N r k) =
        ∑ v ∈ range (P.q N + 1), palindromicRatResidue p (filterCoeffRat P N v) *
          palindromicRatResidue p (rawCatalanCoeffRat P N r (P.b N + k + v)) := by
  have hterm : ∀ v ∈ range (P.q N + 1),
      ((filterCoeffRat P N v * rawCatalanCoeffRat P N r (P.b N + k + v)).den : ZMod p) ≠ 0 :=
    fun v _ => (rational_residue_mul (filterCoeff_den P N v)
      (rawCatalanCoeff_den P hp2 N r _)).1
  have hs := rational_residue_sum (p := p) (range (P.q N + 1)) _ hterm
  refine ⟨hs.1, ?_⟩
  unfold filteredCatalanCoeffRat
  have h2 : palindromicRatResidue p (∑ v ∈ range (P.q N + 1),
      filterCoeffRat P N v * rawCatalanCoeffRat P N r (P.b N + k + v)) =
      ∑ v ∈ range (P.q N + 1), palindromicRatResidue p
        (filterCoeffRat P N v * rawCatalanCoeffRat P N r (P.b N + k + v)) := hs.2
  rw [h2]
  apply Finset.sum_congr rfl
  intro v hv
  exact palindromicRatResidue_mul (filterCoeff_den P N v) (rawCatalanCoeff_den P hp2 N r _)

/-- Lemma L: the reduction of the displacement matrix at `N = p`. -/
theorem filtered_disp_block (P : Parameters) (hP : Admissible P) (hp2 : p ≠ 2) {r0 : ℕ}
    (hr : r0 < P.n0) (i ell : Fin p) (k0 : ℕ) :
    ((filteredCatalanCoeffRat P p (p * r0 + i.val) (ell.val + p * k0)).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p (filteredCatalanCoeffRat P p (p * r0 + i.val) (ell.val + p * k0)) =
        eps p * (palindromicTransitionMatrix p ell i *
            palindromicRatResidue p (filteredCatalanCoeffRat P 1 r0 k0) +
          palindromicReversedTransitionMatrix p ell i *
            palindromicRatResidue p (filteredCatalanCoeffRat P 1 (r0 + 1) k0)) := by
  obtain ⟨hden, hres⟩ := filtered_expand P hp2 p (p * r0 + i.val) (ell.val + p * k0)
  refine ⟨hden, ?_⟩
  rw [hres]
  -- digit reduction of the filter
  have hdigit : ∀ v ∈ range (P.q p + 1),
      palindromicRatResidue p (filterCoeffRat P p v) *
          palindromicRatResidue p (rawCatalanCoeffRat P p (p * r0 + i.val)
            (P.b p + (ell.val + p * k0) + v)) =
        if v % p = 0 then
          ((-1 : ZMod p) ^ (v / p) * (P.q0.choose (v / p) : ZMod p)) *
            palindromicRatResidue p (rawCatalanCoeffRat P p (p * r0 + i.val)
              (P.b p + (ell.val + p * k0) + v)) else 0 := by
    intro v _
    have hd := (filterCoeffRat_prime_digit_reduction P (p := p) (v := v)).2
    change palindromicRatResidue p (filterCoeffRat P p v) = _ at hd
    rw [hd]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hdigit]
  have hq : P.q p = P.q0 * p := rfl
  rw [hq, oddPrime_multiple_sum_gather hp.out.pos
    (fun v => ((-1 : ZMod p) ^ (v / p) * (P.q0.choose (v / p) : ZMod p)) *
      palindromicRatResidue p (rawCatalanCoeffRat P p (p * r0 + i.val)
        (P.b p + (ell.val + p * k0) + v)))]
  -- the base filtered coefficients
  have hbase : ∀ r : ℕ, palindromicRatResidue p (filteredCatalanCoeffRat P 1 r k0) =
      ∑ u ∈ range (P.q0 + 1), ((-1 : ZMod p) ^ u * (P.q0.choose u : ZMod p)) *
        palindromicRatResidue p (rawCatalanCoeffRat P 1 r (P.b0 + k0 + u)) := by
    intro r
    have e1 : P.q 1 = P.q0 := Nat.mul_one _
    have e2 : P.b 1 = P.b0 := Nat.mul_one _
    rw [(filtered_expand P hp2 1 r k0).2, e1, e2]
    apply Finset.sum_congr rfl
    intro u _
    rw [filterCoeff_residue P p 1 u, e1]
  rw [hbase r0, hbase (r0 + 1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hidx : P.b p + (ell.val + p * k0) + u * p = p * (P.b0 + k0 + u) + ell.val := by
    simp only [Parameters.b]; ring
  rw [Nat.mul_div_cancel u hp.out.pos, hidx, raw_block P hP hp2 hr i ell (P.b0 + k0 + u)]
  ring

end CatalanCore.GNV
