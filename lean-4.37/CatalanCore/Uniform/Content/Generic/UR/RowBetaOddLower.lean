module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddPaired
public import CatalanMeasure.Parametric.LowerPrimePool

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset CatalanMeasure.Parametric OAI.InternalCatalan
open scoped BigOperators

noncomputable section

theorem betaLowerPairedVector_den_ne_zero {P : Parameters}
    {N p : ℕ} [Fact p.Prime] (hp2 : p≠2) (hg : 2*P.g N < P.n N)
    (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0)
    (j : Fin (lowerPairedSize P N p)) (r : Fin (P.n N)) :
    ((lowerPairedVector P z N p j r).den : ZMod p)≠0 :=by
  let ell :=(Fintype.equivFin ↥(lowerPairSet P N p)).symm j
  have hb :=lowerPairSet_bounds ell.property
  have hhigh : p+ell.val<P.H N :=by have hh :=hb.2.2.2.1;unfold Parameters.H Parameters.C;omega
  exact betaRawEntry_pairPrime_integral hp2 hg r.isLt hb.2.1 hb.2.2.1 hhigh hb.2.2.2.2.le z hz

theorem betaLowerPhysicalCombination_valuation {P : Parameters}
    {N p : ℕ} [Fact p.Prime] (hp2 : p≠2) (hg : 2*P.g N < P.n N) (hH : P.H N<p^2)
    (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0)
    (g : lowerPhysicalIndex P N p → Fin (P.n N) → ℤ) :
    -(lowerPrimeLoss P N p:ℤ) ≤ padicValRat p
      (Matrix.of fun r k : Fin (P.n N) =>∑ i,lowerPhysicalColumn P z N p i r*(g i k:ℚ)).det :=by
  have hh :=oddPhysicalCombination_valuation_lower (p :=p) (n :=P.n N)
    (lowerRetainedVector P z N p) (lowerPairedVector P z N p)
    (fun j : Fin 0 =>Fin.elim0 j) (fun j : Fin 0 =>Fin.elim0 j) (fun j : Fin 0 =>Fin.elim0 j)
    (fun i k =>(g i k:ℚ)) (lowerRetainedVector_den_ne_zero hp2 hH z hz)
    (betaLowerPairedVector_den_ne_zero hp2 hg z hz)
    (by intro j;exact Fin.elim0 j) (by intro j;exact Fin.elim0 j)
    (by intro j;exact Fin.elim0 j) (by intro i k;simp)
  simpa only [lowerPhysical_loss_eq,lowerPhysicalColumn] using hh

theorem betaDeterminant_lowerPrime_valuation {P : Parameters}
    {N p : ℕ} [Fact p.Prime] (hp2 : p≠2) (hg : 2*P.g N < P.n N) (hH : P.H N<p^2)
    (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p)≠0) :
    -(lowerPrimeLoss P N p:ℤ) ≤ padicValRat p (CatalanMeasure.Parametric.determinantRat P z N) :=by
  have hmatrix : (fun r k : Fin (P.n N) =>CatalanMeasure.Parametric.filteredEntryRat P z N r.val k.val)=
      (Matrix.of fun r k : Fin (P.n N) =>∑ i : lowerPhysicalIndex P N p,
        lowerPhysicalColumn P z N p i r*(lowerFilteredCoeff i k:ℚ)) :=by
    funext r k
    exact filteredEntry_eq_lower_physical_sum z r k
  unfold CatalanMeasure.Parametric.determinantRat
  rw [hmatrix]
  exact betaLowerPhysicalCombination_valuation hp2 hg hH z hz lowerFilteredCoeff

end

end CatalanCore.Uniform.Content.Generic.UR
