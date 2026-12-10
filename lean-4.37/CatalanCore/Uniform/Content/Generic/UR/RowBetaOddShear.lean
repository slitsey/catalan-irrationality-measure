module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddCentral
public import CatalanMeasure.Parametric.ShearedPrimeColumns

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset OAI.InternalCatalan CatalanMeasure.Parametric
open scoped BigOperators

noncomputable section

theorem betaLeadingU_zero {P : Parameters}
    {p N r ell : ℕ} [Fact p.Prime] (hg : 2*P.g N < P.n N) (hr : r<P.n N) (hA : ell ≤ P.A N) :
    paramLeadingU P p N r ell=0 :=by
  let F : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  have hF : ∀ i,i<P.A N → F.coeff i=0 :=by
    intro i hi;simp only [F,coeff_map,betaRowP_low hg hr hi,map_zero]
  have hG : ((CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))).coeff ell=0 :=by
    simp only [coeff_map,betaRowD_low hg hr (show ell<P.A N+1 by omega),map_zero]
  unfold paramLeadingU
  have hc : X*F*oddPrimeWeight p=X*oddPrimeWeight p*F :=by ring
  rw [hc,weighted_prime_coeff_zero_low F hF hA,hG]
  ring

theorem betaRepresentative_scaledReduction (P : Parameters) {p N r ell : ℕ} [hp : Fact p.Prime]
    (hg : 2*P.g N < P.n N) (hp2 : p ≠ 2) (hN : 0 < N) (hr : r < P.n N)
    (hpH : p ≤ P.H N) (hH : P.H N ≤ 2 * p) (hell : ell < P.H N - p)
    (_hrep : paramRepresented P p N ell) (z : ℚ) (hz : (z.den : ZMod p) ≠ 0) :
    (((p : ℚ) ^ 2 * paramRepresentativeRat P z p N r ell).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p ((p : ℚ) ^ 2 * paramRepresentativeRat P z p N r ell) =
        paramLeadingV P p N r ell := by
  have hellp : ell < p := by omega
  have hwidth : P.H N ≤ ell + 2 * p := by omega
  have hhigh : p + ell < P.H N := by omega
  have hzp : (((p:ℚ)*z).den : ZMod p)≠0 :=(rational_residue_mul (a :=(p:ℚ)) (by simp) hz).1
  by_cases hb : P.b N ≤ ell
  · rw [paramRepresentativeRat, ite_eq_left hb]
    exact betaRawEntry_lowLeading (r :=r) hp2 hr hellp hwidth hhigh z hzp
  · have hellA : ell ≤ P.A N := by
      unfold Parameters.A
      omega
    have hU := betaLeadingU_zero (p :=p) hg hr hellA
    have hraw := betaRawEntry_highLeading (r :=r) hp2 hr hellp hwidth hhigh z hzp
    rw [paramRepresentativeRat, ite_eq_right hb, mul_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Rat.neg_den] using hraw.1
    · have hneg :
          palindromicRatResidue p (-((p : ℚ) ^ 2 * CatalanMeasure.Parametric.rawEntryRat P z N r (p + ell))) =
            -palindromicRatResidue p ((p : ℚ) ^ 2 * CatalanMeasure.Parametric.rawEntryRat P z N r (p + ell)) := by
        simp only [palindromicRatResidue, Rat.neg_num, Rat.neg_den, Int.cast_neg, neg_div]
      rw [hneg, hraw.2, hU, zero_sub, neg_neg]

theorem betaSheared_scaledReduction (P : Parameters) {p N r j : ℕ} [hp : Fact p.Prime]
    (hg : 2*P.g N < P.n N) (hp2 : p ≠ 2) (hN : 0 < N) (hr : r < P.n N)
    (hpH : p ≤ P.H N) (hH : P.H N ≤ 2 * p)
    (hjlo : P.H N - p ≤ j) (hj : j < p) (z : ℚ) (hz : (z.den : ZMod p) ≠ 0) :
    (((p : ℚ) * paramShearedRat P z p N r j).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p ((p : ℚ) * paramShearedRat P z p N r j) =
        -(∑ ell ∈ Finset.range (P.H N - p),
          if ¬paramRepresented P p N ell then
            paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p)
          else 0) := by
  classical
  let f : ℕ → ℚ := fun ell =>
    if paramRepresented P p N ell then
      (p : ℚ) ^ 2 * paramRepresentativeRat P z p N r ell /
        ((j - ell : ℕ) : ℚ)
    else 0
  have hterm (ell : ℕ) (hell : ell ∈ Finset.range (P.H N - p)) :
      ((f ell).den : ZMod p) ≠ 0 ∧
        palindromicRatResidue p (f ell) =
          if paramRepresented P p N ell then
            paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p)
          else 0 := by
    by_cases hrep : paramRepresented P p N ell
    · have hellJ := Finset.mem_range.mp hell
      have hrepR := betaRepresentative_scaledReduction P
        hg hp2 hN hr hpH hH hellJ hrep z hz
      have hellj : ell < j := hellJ.trans_le hjlo
      have hdpos : 0 < j - ell := by omega
      have hdlt : j - ell < p := by omega
      have hden : ((j - ell : ℕ) : ZMod p) ≠ 0 := by
        intro hzero
        exact (Nat.not_dvd_of_pos_of_lt hdpos hdlt)
          ((ZMod.natCast_eq_zero_iff (j - ell) p).mp hzero)
      have hinv := nat_fraction_reduced_residue (p := p) 1 (j - ell) hden
      simp only [Nat.cast_one] at hinv
      have hinvR : palindromicRatResidue p (1 / ((j - ell : ℕ) : ℚ)) =
          1 / ((j - ell : ℕ) : ZMod p) := hinv.2
      have hprod := rational_residue_mul hrepR.1 hinv.1
      have heq : f ell =
          ((p : ℚ) ^ 2 * paramRepresentativeRat P z p N r ell) *
            (1 / ((j - ell : ℕ) : ℚ)) := by
        dsimp only [f]
        rw [ite_eq_left hrep]
        ring
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact hprod.1
      · rw [heq, palindromicRatResidue_mul hrepR.1 hinv.1,
          hrepR.2, hinvR, ite_eq_left hrep]
        ring
    · simp [f, hrep, palindromicRatResidue]
  have hsum := rational_residue_sum (Finset.range (P.H N - p)) f
    (fun ell hell => (hterm ell hell).1)
  have hsumR : palindromicRatResidue p (∑ ell ∈ Finset.range (P.H N - p), f ell) =
      ∑ ell ∈ Finset.range (P.H N - p),
        if paramRepresented P p N ell then
          paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p)
        else 0 := by
    calc
      _ = ∑ ell ∈ Finset.range (P.H N - p), palindromicRatResidue p (f ell) := hsum.2
      _ = _ := Finset.sum_congr rfl (fun ell hell => (hterm ell hell).2)
  have hcentral := betaRawEntry_centralLayer (r :=r) hr hp2 hN hpH hH hjlo hj z hz
  have hadd := rational_residue_add hcentral.1 hsum.1
  have hscale : (p : ℚ) * paramShearedRat P z p N r j =
      (p : ℚ) * CatalanMeasure.Parametric.rawEntryRat P z N r j + ∑ ell ∈ Finset.range (P.H N - p), f ell := by
    unfold paramShearedRat
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro ell hell
    dsimp only [f]
    split_ifs <;> ring
  have hpartition :
      (∑ ell ∈ Finset.range (P.H N - p),
        paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p)) =
      (∑ ell ∈ Finset.range (P.H N - p),
        if paramRepresented P p N ell then
          paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p) else 0) +
      (∑ ell ∈ Finset.range (P.H N - p),
        if ¬paramRepresented P p N ell then
          paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ell hell
    by_cases hrep : paramRepresented P p N ell <;> simp [hrep]
  refine ⟨?_, ?_⟩
  · rw [hscale]
    exact hadd.1
  · rw [hscale, palindromicRatResidue_add hcentral.1 hsum.1,
      hcentral.2, hsumR, hpartition]
    ring







open scoped BigOperators

theorem betaCentralRemainder_den_ne_zero (P : Parameters) {p N r j : ℕ} [Fact p.Prime]
    (hg : 2*P.g N < P.n N) (hp2 : p ≠ 2) (hN : 0 < N) (hr : r < P.n N) (hpH : p ≤ P.H N)
    (hH : P.H N ≤ 2 * p) (hjlo : P.H N - p ≤ j) (hj : j < p)
    (z : ℚ) (hz : (z.den : ZMod p) ≠ 0) :
    ((paramCentralRemainderRat P z p N r j).den : ZMod p) ≠ 0 := by
  have hc := betaSheared_scaledReduction P hg hp2 hN hr hpH hH hjlo hj z hz
  have he := paramExceptionalPartRat_reduction P (r := r) hjlo hj z
  exact rational_remainder_den_ne_zero_of_scaled_residue_eq hc.1 he.1
    (hc.2.trans he.2.symm)

end

end CatalanCore.Uniform.Content.Generic.UR
