module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddShear
public import CatalanMeasure.Parametric.UpperPrimeValuation

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset OAI.InternalCatalan CatalanMeasure.Parametric
open scoped BigOperators

noncomputable section

theorem betaUpperPairIndex_bounds (P : Parameters) {p N ell : ℕ}
    (hH : P.H N ≤ 2*p)
    (hell : ell∈Finset.Ico (P.b N) (min (P.A N) (P.L N-p))) :
    ell∈paramUpperRetainedSet P p N ∧ p+ell∈paramUpperPairHighSet P p N ∧
      ell<p ∧ ell<P.H N-p :=by
  have hLH : P.L N ≤ P.H N := by unfold Parameters.H Parameters.C; omega
  have he :=Finset.mem_Ico.mp hell
  have hellp : ell<p :=by omega
  have hellJ : ell<P.H N-p :=by omega
  have hnot : ell∉paramUpperPairHighSet P p N :=by
    intro hh
    simp only [paramUpperPairHighSet,Finset.mem_Ico] at hh
    omega
  refine ⟨?_,?_,hellp,hellJ⟩
  · exact (paramUpperRetainedSet_mem_iff P p N ell).mpr ⟨he.1,by omega,Or.inl hellJ,hnot⟩
  · exact (paramUpperPairHighSet_mem_iff P p N (p+ell)).mpr ⟨ell,he.1,he.2,rfl⟩

theorem betaUpperRetainedVector_den_ne_zero (P : Parameters) {p N : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hHsq : P.H N < p ^ 2) (z : ℚ) (hz : (z.den : ZMod p) ≠ 0)
    (j : Fin (paramUpperRetainedSize P p N)) (r : Fin (P.n N)) :
    ((paramUpperRetainedVector P z p N j r).den : ZMod p) ≠ 0 := by
  let v := (Fintype.equivFin ↥(paramUpperRetainedSet P p N)).symm j
  have hraw := paramUpperRetainedSet_subset_raw P p N v.property
  have hvL := (Finset.mem_Ico.mp hraw).2
  have hvH : v.val < P.H N := by unfold Parameters.H Parameters.C at *;omega
  have hzp : (((p:ℚ)*z).den : ZMod p)≠0 :=(rational_residue_mul (a :=(p:ℚ)) (by simp) hz).1
  exact (scaledRawEntry_transfer (r :=r.val) hp2 hHsq hvH z hzp).1

theorem betaUpperPairedVector_den_ne_zero (P : Parameters) {p N : ℕ} [Fact p.Prime]
    (hg : 2*P.g N < P.n N) (hp2 : p ≠ 2) (hH : P.H N ≤ 2 * p)
    (z : ℚ) (hz : (z.den : ZMod p) ≠ 0)
    (j : Fin (paramUpperPairedSize P p N)) (r : Fin (P.n N)) :
    ((paramUpperPairedVector P z p N j r).den : ZMod p) ≠ 0 := by
  let v := (Fintype.equivFin ↥(paramUpperPairHighSet P p N)).symm j
  obtain ⟨ell, hb, hell, hveq⟩ :=
    (paramUpperPairHighSet_mem_iff P p N v.val).mp v.property
  have hbounds := betaUpperPairIndex_bounds P hH
    (Finset.mem_Ico.mpr ⟨hb, hell⟩)
  have hsub : v.val - p = ell := by omega
  have hwidth : P.H N ≤ ell + 2 * p := by omega
  have hhigh : p + ell < P.H N := by have := hbounds.2.2.2; omega
  have hA : ell ≤ P.A N := by omega
  have hzp : (((p:ℚ)*z).den : ZMod p)≠0 :=(rational_residue_mul (a :=(p:ℚ)) (by simp) hz).1
  have hpair := betaRawEntry_pairPrime_integral hp2 hg r.isLt
    hbounds.2.2.1 hwidth hhigh hA z hzp
  change (((p : ℚ) * (CatalanMeasure.Parametric.rawEntryRat P z N r.val v.val +
    CatalanMeasure.Parametric.rawEntryRat P z N r.val (v.val - p))).den : ZMod p) ≠ 0
  rw [hsub, hveq, add_comm (CatalanMeasure.Parametric.rawEntryRat P z N r.val (p + ell)) (CatalanMeasure.Parametric.rawEntryRat P z N r.val ell)]
  exact hpair

theorem betaUpperIntegralVector_den_ne_zero (P : Parameters) {p N : ℕ} [Fact p.Prime]
    (hg : 2*P.g N < P.n N) (hp2 : p ≠ 2) (hN : 0 < N) (hpH : p ≤ P.H N) (hH : P.H N ≤ 2 * p)
    (z : ℚ) (hz : (z.den : ZMod p) ≠ 0)
    (j : Fin (paramUpperCentralSize P p N)) (r : Fin (P.n N)) :
    ((paramUpperIntegralVector P z p N j r).den : ZMod p) ≠ 0 := by
  let v := (Fintype.equivFin ↥(paramUpperCentralSet P p N)).symm j
  have hv := (paramUpperCentralSet_mem_iff P p N v.val).mp v.property
  exact betaCentralRemainder_den_ne_zero P hg hp2 hN r.isLt hpH hH
    hv.2.2.1 hv.2.2.2 z hz

theorem betaUpperPhysicalCombination_valuation (P : Parameters) 
    {N p : ℕ} [Fact p.Prime] (hshape : 2*P.g N < P.n N) (hp2 : p≠2) (hN : 0<N) (hHsq : P.H N<p^2)
    (hpH : p ≤ P.H N) (hH : P.H N ≤ 2*p)
    (z : ℚ) (hz : (z.den : ZMod p)≠0)
    (g : paramUpperPhysicalIndex P p N → Fin (P.n N) → ℚ)
    (hg : ∀ i k,((g i k).den : ZMod p)≠0) :
    -(upperPrimeLoss P N p:ℤ) ≤ padicValRat p
      (Matrix.of fun r k : Fin (P.n N) =>∑ i,paramUpperPhysicalColumn P z p N i r*g i k).det :=by
  have hh :=oddPhysicalCombination_valuation_lower (p :=p) (n :=P.n N)
    (paramUpperRetainedVector P z p N) (paramUpperPairedVector P z p N)
    (paramUpperIntegralVector P z p N) (paramUpperExceptionalVector P p N)
    (paramUpperExceptionalCoeff P p N) g
    (betaUpperRetainedVector_den_ne_zero P hp2 hHsq z hz)
    (betaUpperPairedVector_den_ne_zero P hshape hp2 hH z hz)
    (betaUpperIntegralVector_den_ne_zero P hshape hp2 hN hpH hH z hz)
    (paramUpperExceptionalVector_den_ne_zero P)
    (paramUpperExceptionalCoeff_den_ne_zero P) hg
  simpa only [upperPrimeLoss,paramUpperPhysicalColumn] using hh

theorem betaDeterminant_upperPrime_valuation (P : Parameters) 
    {N p : ℕ} [Fact p.Prime] (hg : 2*P.g N < P.n N) (hp2 : p≠2) (hN : 0<N) (hHsq : P.H N<p^2)
    (hpH : p ≤ P.H N) (hH : P.H N ≤ 2*p)
    (hbp : P.b N<p) (hJL : P.H N-p ≤ P.L N)
    (z : ℚ) (hz : (z.den : ZMod p)≠0) :
    -(upperPrimeLoss P N p:ℤ) ≤ padicValRat p (CatalanMeasure.Parametric.determinantRat P z N) :=by
  have hmatrix : (fun r k : Fin (P.n N) =>CatalanMeasure.Parametric.filteredEntryRat P z N r.val k.val)=
      (Matrix.of fun r k : Fin (P.n N) =>∑ i : paramUpperPhysicalIndex P p N,
        paramUpperPhysicalColumn P z p N i r*upperFilteredCoeff P N p i k) :=by
    funext r k
    exact filteredEntry_eq_upper_physical_sum P hN hH hbp hJL z r k
  unfold CatalanMeasure.Parametric.determinantRat
  rw [hmatrix]
  exact betaUpperPhysicalCombination_valuation P hg hp2 hN hHsq hpH hH z hz
    (upperFilteredCoeff P N p) (upperFilteredCoeff_den P)

end

end CatalanCore.Uniform.Content.Generic.UR
