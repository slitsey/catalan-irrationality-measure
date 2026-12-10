module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddSupport
public import CatalanMeasure.Parametric.PairedPrimeColumns

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset CatalanMeasure.Parametric OAI.InternalCatalan
open scoped BigOperators

noncomputable section

theorem betaRawEntry_primeDigitPair {P : Parameters} {p N r j : ℕ} [hp : Fact p.Prime]
    (hr : r < P.n N) (hp2 : p≠2) (hH : P.H N<p^2)
    (hj : j<P.H N) (z : ℚ) (hzp : (((p:ℚ)*z).den : ZMod p)≠0) :
    palindromicRatResidue p ((p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r j)=
      primeDigitPair (P.H N) p j ((CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p)))
        ((CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))) := by
  rw [(scaledRawEntry_transfer hp2 hH hj z hzp).2]
  have hraw :=(raw_zero_digit_reduction P (r:=r) hp2 hH hj).2
  let F :=(CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  let G :=(CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))
  have hF (i : ℕ) (hi : P.H N ≤ i) : F.coeff i=0 := by
    simp only [F,coeff_map,betaRowP_high hr hi,map_zero]
  have hG (i : ℕ) (hi : P.H N ≤ i) : G.coeff i=0 := by
    simp only [G,coeff_map,betaRowD_high hr hi,map_zero]
  have hell :=Nat.mod_lt j hp.out.pos
  have hdecomp : j=j/p*p+j%p :=by
    simpa only [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div j p).symm
  have hP :=oddPrime_P_coefficient_contraction_support (k:=j/p) hp.out.pos hell F hF
    (fun v => palindromicRatResidue p (momentRatSigned v (j/p)))
  have hD :=oddPrime_residue_sum_gather hp.out.pos hell (fun i => G.coeff i)
    (fun v => palindromicRatResidue p (zetaRat v (j/p))) hG
  simp only [F,G,coeff_map,ZModIntCast_apply,← hdecomp] at hP hD
  simp only [palindromicRatResidue] at hP hD
  change palindromicRatResidue p ((p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P 0 N r j)=_ at hraw
  rw [hraw]
  unfold primeDigitPair primeDigitSample
  rw [show X*oddPrimeWeight p*F=X*F*oddPrimeWeight p by ring]
  simp only [F,G,coeff_map,ZModIntCast_apply,palindromicRatResidue]
  rw [← hP,← hD]
  apply congrArg₂ (fun a b : ZMod p => a-(3/2)*b) rfl
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mul_ite,mul_zero,palindromicRatResidue]

theorem betaRawEntry_pairPrime_integral {P : Parameters} 
    {p N r ell : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (hg : 2*P.g N < P.n N) (hr : r<P.n N)
    (hell : ell<p) (hwidth : P.H N ≤ ell+2*p) (hhigh : p+ell<P.H N)
    (hA : ell ≤ P.A N) (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0) :
    (((p:ℚ)*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))).den : ZMod p)≠0 :=by
  have hp3 : 3 ≤ p :=by have hh :=hp.out.two_le;omega
  have hH : P.H N<p^2 :=by nlinarith only [hwidth,hell,hp3]
  have hellH : ell<P.H N :=by omega
  let F : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  let G : (ZMod p)[X] :=(CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))
  have hF : ∀ i,P.H N ≤ i → F.coeff i=0 :=by
    intro i hi
    simp only [F,coeff_map,betaRowP_high hr hi,map_zero]
  have hG : ∀ i,P.H N ≤ i → G.coeff i=0 :=by
    intro i hi
    simp only [G,coeff_map,betaRowD_high hr hi,map_zero]
  have hFlo : ∀ i,i<P.A N → F.coeff i=0 :=by
    intro i hi
    simp only [F,coeff_map,betaRowP_low hg hr hi,map_zero]
  have hGell : G.coeff ell=0 :=by
    simp only [G,coeff_map,betaRowD_low hg hr (show ell<P.A N+1 by omega),map_zero]
  have hHpos : 0<P.H N :=by omega
  have hdlo :=(scaledRawEntry_transfer (r :=r) hp2 hH hellH z hz).1
  have hdhi :=(scaledRawEntry_transfer (r :=r) hp2 hH hhigh z hz).1
  have he : (p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))=
      (p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r ell+(p:ℚ)^2*CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell) :=by ring
  have hden : (((p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell))).den : ZMod p)≠0 :=by
    rw [he]
    exact (rational_residue_add hdlo hdhi).1
  have hres : palindromicRatResidue p ((p:ℚ)^2*(CatalanMeasure.Parametric.rawEntryRat P z N r ell+
      CatalanMeasure.Parametric.rawEntryRat P z N r (p+ell)))=0 :=by
    rw [he,palindromicRatResidue_add hdlo hdhi,
      betaRawEntry_primeDigitPair hr hp2 hH hellH z hz,
      betaRawEntry_primeDigitPair hr hp2 hH hhigh z hz]
    rw [primeDigitPair_columns hHpos hell hwidth F G hF hG,
      weighted_prime_coeff_zero_low F hFlo hA,hGell]
    ring
  exact rational_prime_scaled_den_ne_zero_of_prime_sq_residue_zero hden hres

end

end CatalanCore.Uniform.Content.Generic.UR
