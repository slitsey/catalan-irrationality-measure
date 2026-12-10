module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddPaired
public import CatalanMeasure.Parametric.LowHighPrimeColumns

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset OAI.InternalCatalan CatalanMeasure.Parametric
open scoped BigOperators

noncomputable section

theorem betaRowP_momentCentralReduction {P : Parameters} {p N r j : ℕ} [hp : Fact p.Prime]
    (hr : r < P.n N) (hp2 : p ≠ 2) (hN : 0 < N) (hpH : p ≤ P.H N) (hH : P.H N ≤ 2 * p)
    (hjlo : P.H N - p ≤ j) (hj : j < p) :
    (((p : ℚ) * (∑ t ∈ Finset.range (P.H N),
      ((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ) * momentRat t j)).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p ((p : ℚ) * (∑ t ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ) * momentRat t j)) =
        -(∑ ell ∈ Finset.range (P.H N - p),
          (2 * (X * ((CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))) * oddPrimeWeight p).coeff (2*p+ell)) / ((j - ell : ℕ) : ZMod p)) := by
  let f : ℕ → ℚ := fun t => ((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ) * ((p : ℚ) * momentRat t j)
  let c : ℕ → ℕ → ZMod p := fun t ell =>
    if p + ell ≤ t then (2 * (oddPrimeWeight p).coeff (2 * p + ell - 1 - t)) /
      ((j - ell : ℕ) : ZMod p) else 0
  have hterm (t : ℕ) (ht : t ∈ Finset.range (P.H N)) :
      ((f t).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p (f t) = ((CatalanMeasure.Parametric.rowP P N r).coeff t : ZMod p) *
        (-(∑ ell ∈ Finset.range (P.H N - p), c t ell)) := by
    have ht' := Finset.mem_range.mp ht
    have hm := momentRat_central_reduction hp2 hj (show t < p + j by omega)
    have hprod := rational_residue_mul (p := p) (a := ((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ))
      (by simp) hm.1
    have htrim := oddPrime_central_strip_range hp.out.pos hpH ht' hjlo
      (fun ell => (2 * (oddPrimeWeight p).coeff (2 * p + ell - 1 - t)) /
        ((j - ell : ℕ) : ZMod p))
    refine ⟨hprod.1, ?_⟩
    change palindromicRatResidue p
      (((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ) * ((p : ℚ) * momentRat t j)) = _
    rw [palindromicRatResidue_mul (by simp) hm.1, palindromicRatResidue_intCast,
      hm.2, htrim]
  have hs := rational_residue_sum (Finset.range (P.H N)) f (fun t ht => (hterm t ht).1)
  have hscale : (p : ℚ) * (∑ t ∈ Finset.range (P.H N),
      ((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ) * momentRat t j) = ∑ t ∈ Finset.range (P.H N), f t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [f]
    ring
  let F : (ZMod p)[X] := (CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  have hP : ∀ t, P.H N ≤ t → F.coeff t = 0 := by
    intro t ht
    simp only [F, coeff_map, betaRowP_high hr ht, map_zero]
  have hcast (a : ℤ) : (Int.castRingHom (ZMod p)) a = (a : ZMod p) := rfl
  have hcoefficient (ell : ℕ) :
      (∑ t ∈ Finset.range (P.H N), ((CatalanMeasure.Parametric.rowP P N r).coeff t : ZMod p) * c t ell) =
        (2 * (X * ((CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))) * oddPrimeWeight p).coeff (2*p+ell)) / ((j - ell : ℕ) : ZMod p) := by
    have hcoef := oddPrime_central_P_coefficient (ell := ell) hp.out.pos hH F hP
    have hcoef' :
        (∑ t ∈ Finset.range (P.H N), ((CatalanMeasure.Parametric.rowP P N r).coeff t : ZMod p) *
          (if p + ell ≤ t then 2 * (oddPrimeWeight p).coeff (2 * p + ell - 1 - t) else 0)) =
          2 * (X * ((CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))) * oddPrimeWeight p).coeff (2*p+ell) := by
      simpa only [F, coeff_map, hcast] using hcoef
    rw [← hcoef']
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [c]
    split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [hscale]
    exact hs.1
  · rw [hscale]
    calc
      palindromicRatResidue p (∑ t ∈ Finset.range (P.H N), f t) =
          ∑ t ∈ Finset.range (P.H N), palindromicRatResidue p (f t) := hs.2
      _ = ∑ t ∈ Finset.range (P.H N), ((CatalanMeasure.Parametric.rowP P N r).coeff t : ZMod p) *
          (-(∑ ell ∈ Finset.range (P.H N - p), c t ell)) :=
        Finset.sum_congr rfl (fun t ht => (hterm t ht).2)
      _ = -(∑ ell ∈ Finset.range (P.H N - p), ∑ t ∈ Finset.range (P.H N),
          ((CatalanMeasure.Parametric.rowP P N r).coeff t : ZMod p) * c t ell) := by
        simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro ell hell
        exact hcoefficient ell

theorem betaRawEntry_centralLayer {P : Parameters} {p N r j : ℕ} [hp : Fact p.Prime]
    (hr : r < P.n N) (hp2 : p ≠ 2) (hN : 0 < N) (hpH : p ≤ P.H N) (hH : P.H N ≤ 2 * p)
    (hjlo : P.H N - p ≤ j) (hj : j < p) (z : ℚ) (hz : (z.den : ZMod p) ≠ 0) :
    (((p : ℚ) * CatalanMeasure.Parametric.rawEntryRat P z N r j).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p ((p : ℚ) * CatalanMeasure.Parametric.rawEntryRat P z N r j) =
        -(∑ ell ∈ Finset.range (P.H N - p),
          paramLeadingV P p N r ell / ((j - ell : ℕ) : ZMod p)) := by
  let A : ℚ := (p : ℚ) * (∑ t ∈ Finset.range (P.H N),
    ((CatalanMeasure.Parametric.rowP P N r).coeff t : ℚ) * momentRat t j)
  let B : ℚ := (p : ℚ) * (∑ t ∈ Finset.range (P.H N),
    ((CatalanMeasure.Parametric.rowD P N r).coeff t : ℚ) * zetaRat t j)
  let C : ℚ := (p : ℚ) * z * CatalanMeasure.Parametric.rawCatalanCoeffRat P N r j
  have hA := betaRowP_momentCentralReduction (r := r) hr hp2 hN hpH hH hjlo hj
  have hB := param_rowD_zeta_central_reduction (r := r) hN hpH hH hjlo hj
  have hC := paramRawCatalanTerm_prime_reduction P hp2 z hz N r j
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    have hpgt : 2 < p := by have := hp.out.two_le; omega
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hpgt) hdiv
  have h32 := nat_fraction_reduced_residue (p := p) 3 2 htwo
  have hBprod := rational_residue_mul h32.1 hB.1
  have hdiff := rational_residue_sub hA.1 hBprod.1
  have hsum := rational_residue_add hdiff.1 hC.1
  have hsplit : (p : ℚ) * CatalanMeasure.Parametric.rawEntryRat P z N r j = A - (3 / 2 : ℚ) * B + C := by
    dsimp only [A, B, C]
    rw [CatalanMeasure.Parametric.rawEntryRat_affine, CatalanMeasure.Parametric.rawEntryRat_zero]
    ring
  have hAR : palindromicRatResidue p A =
      -(∑ ell ∈ Finset.range (P.H N - p),
        (2 * (X*((CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p)))*oddPrimeWeight p).coeff (2*p+ell)) / ((j - ell : ℕ) : ZMod p)) := hA.2
  have hBR : palindromicRatResidue p B =
      -(∑ ell ∈ Finset.range (P.H N - p),
        ((CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))).coeff (p+ell) / ((j - ell : ℕ) : ZMod p)) := hB.2
  have hCR : palindromicRatResidue p C = 0 := hC.2
  have h32R : palindromicRatResidue p (3 / 2 : ℚ) = (3 / 2 : ZMod p) := h32.2
  have hsumR : palindromicRatResidue p (A - (3 / 2 : ℚ) * B + C) =
      palindromicRatResidue p (A - (3 / 2 : ℚ) * B) + palindromicRatResidue p C := hsum.2
  have hdiffR : palindromicRatResidue p (A - (3 / 2 : ℚ) * B) =
      palindromicRatResidue p A - palindromicRatResidue p ((3 / 2 : ℚ) * B) := hdiff.2
  have hprodR : palindromicRatResidue p ((3 / 2 : ℚ) * B) =
      palindromicRatResidue p (3 / 2 : ℚ) * palindromicRatResidue p B := hBprod.2
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact hsum.1
  · rw [hsplit, hsumR, hdiffR, hprodR, hAR, hBR, hCR, h32R, add_zero]
    simp only [paramLeadingV, sub_div, Finset.sum_sub_distrib,
      mul_div_assoc, ← Finset.mul_sum]
    ring

theorem betaRawEntry_pairLeading {P : Parameters}
    {p N r ell : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (hr : r < P.n N)
    (hell : ell<p) (hwidth : P.H N ≤ ell+2*p) (hhigh : p+ell<P.H N)
    (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0) :
    (((p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))).den : ZMod p)≠0 ∧
      palindromicRatResidue p ((p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+
        CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell)))=paramLeadingU P p N r ell :=by
  have hp3 : 3 ≤ p :=by have hh :=hp.out.two_le;omega
  have hH : P.H N<p^2 :=by nlinarith only [hwidth,hell,hp3]
  have hellH : ell<P.H N :=by omega
  let F : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  let G : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))
  have hF : ∀ i,P.H N ≤ i → F.coeff i=0 :=by
    intro i hi;simp only [F,coeff_map,betaRowP_high hr hi,map_zero]
  have hG : ∀ i,P.H N ≤ i → G.coeff i=0 :=by
    intro i hi;simp only [G,coeff_map,betaRowD_high hr hi,map_zero]
  have hdlo :=(scaledRawEntry_transfer (r :=r) hp2 hH hellH z hz).1
  have hdhi :=(scaledRawEntry_transfer (r :=r) hp2 hH hhigh z hz).1
  have he : (p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))=
      (p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r ell+(p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell) :=by ring
  refine ⟨?_,?_⟩
  · rw [he];exact (rational_residue_add hdlo hdhi).1
  · rw [he,palindromicRatResidue_add hdlo hdhi,
      betaRawEntry_primeDigitPair hr hp2 hH hellH z hz,
      betaRawEntry_primeDigitPair hr hp2 hH hhigh z hz]
    rw [primeDigitPair_columns (by omega) hell hwidth F G hF hG]
    unfold paramLeadingU
    have hcomm : X*oddPrimeWeight p*F=X*F*oddPrimeWeight p :=by ring
    rw [hcomm]

theorem betaRawEntry_lowLeading {P : Parameters}
    {p N r ell : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (hr : r < P.n N)
    (hell : ell<p) (hwidth : P.H N ≤ ell+2*p) (hhigh : p+ell<P.H N)
    (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0) :
    (((p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r ell).den : ZMod p)≠0 ∧
      palindromicRatResidue p ((p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r ell)=paramLeadingV P p N r ell :=by
  have hp3 : 3 ≤ p :=by have hh :=hp.out.two_le;omega
  have hH : P.H N<p^2 :=by nlinarith only [hwidth,hell,hp3]
  have hellH : ell<P.H N :=by omega
  let F : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  let G : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))
  let Q : (ZMod p)[X] :=X*oddPrimeWeight p*F
  have hF : ∀ i,P.H N ≤ i → F.coeff i=0 :=by
    intro i hi;simp only [F,coeff_map,betaRowP_high hr hi,map_zero]
  have hG : ∀ i,P.H N ≤ i → G.coeff i=0 :=by
    intro i hi;simp only [G,coeff_map,betaRowD_high hr hi,map_zero]
  refine ⟨(scaledRawEntry_transfer hp2 hH hellH z hz).1,?_⟩
  rw [betaRawEntry_primeDigitPair hr hp2 hH hellH z hz]
  unfold primeDigitPair primeDigitSample
  rw [Nat.mod_eq_of_lt hell,Nat.div_eq_of_lt hell]
  have hM : (∑ v ∈ range (P.H N+1),Q.coeff (v*p+ell)*
      palindromicRatResidue p (momentRatSigned ((v:ℤ)-1) 0))=2*Q.coeff (2*p+ell) :=by
    rw [sum_eq_single 2]
    · norm_num [palindromicRatResidue,momentRatSigned,momentRat,boundaryMinus];ring
    · intro v hv hne
      by_cases hv3 : 3 ≤ v
      · have hi : P.H N+p ≤ v*p+ell :=by nlinarith only [hwidth,hp.out.pos,hv3]
        rw [weighted_prime_coeff_zero_high hp.out.pos F hF hi,zero_mul]
      · have hc : v=0 ∨ v=1 :=by omega
        rcases hc with rfl | rfl <;>
          norm_num [palindromicRatResidue,momentRatSigned,momentRatNegOne,momentRat,boundaryPlus,boundaryMinus]
    · intro hn;exact (hn (mem_range.mpr (by omega))).elim
  have hD : (∑ v ∈ range (P.H N),G.coeff (v*p+ell)*
      palindromicRatResidue p (zetaRat v 0))=G.coeff (p+ell) :=by
    rw [sum_eq_single 1]
    · norm_num [palindromicRatResidue,zetaRat,harmonicRat,sum_range_succ]
    · intro v hv hne
      by_cases hv2 : 2 ≤ v
      · have hi : P.H N ≤ v*p+ell :=by nlinarith only [hwidth,hp.out.pos,hv2]
        rw [hG _ hi,zero_mul]
      · have hv0 : v=0 :=by omega
        subst v;norm_num [palindromicRatResidue,zetaRat,harmonicRat]
    · intro hn;exact (hn (mem_range.mpr (by omega))).elim
  rw [hM,hD]
  unfold paramLeadingV
  have hcomm : Q=X*F*oddPrimeWeight p :=by dsimp only [Q];ring
  rw [hcomm]

theorem betaRawEntry_highLeading {P : Parameters}
    {p N r ell : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (hr : r < P.n N)
    (hell : ell<p) (hwidth : P.H N ≤ ell+2*p) (hhigh : p+ell<P.H N)
    (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0) :
    (((p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell)).den : ZMod p)≠0 ∧
      palindromicRatResidue p ((p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))=
        paramLeadingU P p N r ell-paramLeadingV P p N r ell :=by
  have hlo :=betaRawEntry_lowLeading (r :=r) hp2 hr hell hwidth hhigh z hz
  have hpair :=betaRawEntry_pairLeading (r :=r) hp2 hr hell hwidth hhigh z hz
  have hp3 : 3 ≤ p :=by have hh :=hp.out.two_le;omega
  have hH : P.H N<p^2 :=by nlinarith only [hwidth,hell,hp3]
  have hhi :=(scaledRawEntry_transfer (r :=r) hp2 hH hhigh z hz).1
  refine ⟨hhi,?_⟩
  have hadd :=palindromicRatResidue_add hlo.1 hhi
  have he : (p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))=
      (p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r ell+(p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell) :=by ring
  rw [he,hadd,hlo.2] at hpair
  linear_combination hpair.2

end

end CatalanCore.Uniform.Content.Generic.UR
