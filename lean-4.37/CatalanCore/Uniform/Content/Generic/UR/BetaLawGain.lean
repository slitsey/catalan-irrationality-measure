module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLawRow
public import CatalanCore.Uniform.Content.Generic.UR.BetaLawComb
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolCorank
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussDigit

/-! # Beta law, the gain (CB01)

The gain at a type `T = (π, σ)` is the maximum of the finite values of an explicit family of
Euler atoms:

* the full row atom;
* the F2 row atoms `U = rows X ∪ Y`, for every row subset `X` and every prefix `Y` of the
  plus order (with or without the minus label);
* the F1 row atoms on `(rows X, Y)` with `r ≤ flatMeet`;
* the comb atoms: full (`ε = 0, 1`), minus, and the lines and planes on every row subset `X`
  and every subset `J` of the plus bounds, with the pivot `j` selected by the pure comparison
  guard (`b_j ≤ b_k` on `J` for a line, `b_k ≤ b_j` for a plane).

The family is indexed by fixed finite sets and comparison guards.  There is no list built by a
generator, no `find?`, and no sort.  Every member is a certified lower bound of the actual
corank (`betaLawGain_le_corank`), and the gain lowers the valuation of the formal pencil
(`betaLawGaussGain`), exactly as `betaRawGaussMatrix_atom` does for the generated list.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module Matrix CatalanMeasure.Parametric GaussField
open CatalanCore.Uniform.Content.Generic.HOL

noncomputable section

/-- The `Y` prefix: first `i` plus labels, with or without the minus label. -/
def betaLawY (D : BetaAtomSignature) (x : Fin 4 × Bool) : Finset BetaFunctional :=
  if x.2 then insert betaMinusLabel (betaCovectorPrefix D x.1.val)
  else betaCovectorPrefix D x.1.val

/-- The F2 atom on a flat `U`. -/
def betaLawF2Atom (D : BetaAtomSignature) (U : Finset BetaFunctional) : BetaEulerAtom :=
  betaRowAtom D (betaUniformRank D U) (fun i => betaFlatMeet D U (betaRowLabels (D.active i)))
    (fun j => betaFlatMeet D U (betaCovectorPrefix D (j.val+1)))
    (betaFlatMeet D U {betaMinusLabel})

/-- The F1 atom on the flats `(X, Y)` with `r ≤ flatMeet X Y`. -/
def betaLawF1Atom (D : BetaAtomSignature) (X Y : Finset BetaFunctional) (r : ℕ) : BetaEulerAtom :=
  let s := betaFlatMeet D X Y
  let capA := fun i => min s (betaFlatMeet D X (betaRowLabels (D.active i)) + betaUniformRank D Y - D.dimension)
  let capL := fun j : Fin 3 => betaFlatMeet D X (Y ∩ betaCovectorPrefix D (j.val+1))
  let capM := if betaMinusLabel ∈ Y then betaFlatMeet D X {betaMinusLabel} else 0
  let forced := fun cap : ℕ => r+cap-s
  betaRowAtom D r (forced ∘ capA) (forced ∘ capL) (forced capM)

/-- The comb full atom. -/
def betaLawCombFullAtom (D : BetaAtomSignature) (ε : Bool) : BetaEulerAtom :=
  betaCombAtom D (if ε then 1 else 0) 3
    (fun i => betaCombPlusCapacity D.dimension ε (D.active i)) betaLawCombFullWeights

/-- The comb minus atom. -/
def betaLawCombMinusAtom (D : BetaAtomSignature) : BetaEulerAtom :=
  betaCombAtom D 1 0 (fun _ => 0) (fun _ => 0)

/-- The comb line atom with pivot `j`. -/
def betaLawLineAtom (D : BetaAtomSignature) (ε : Bool) (X : Finset BetaModelRow)
    (j : Fin 3) : BetaEulerAtom :=
  betaCombAtom D (if ε then 1 else 0) 1
    (fun i => if X ⊆ betaModelRows \ D.active i ∨
      betaCombPlusCapacity D.dimension ε (D.active i) = 3 then 1 else 0)
    (fun a => if a=j.castSucc then 1 else 0)

/-- The comb plane atom with pivot `j`. -/
def betaLawPlaneAtom (D : BetaAtomSignature) (ε : Bool) (X : Finset BetaModelRow)
    (j : Fin 3) : BetaEulerAtom :=
  let s := betaCombPlusCapacity D.dimension ε
  betaCombAtom D (if ε then 1 else 0) 2
    (fun i => if X ⊆ D.active i ∨ s (D.active i) = 0 then s (D.active i)
      else s (D.active i)-1)
    (fun a => betaLawCombFullWeights a-(if a=j.castSucc then 1 else 0))

namespace BetaOrders

variable {P : Parameters} {p : ℕ} (T : BetaOrders P p)

/-- The comparison guard of a line: the pivot has the least bound on `J`, and the row
subset passes the coordinate test. -/
def lineGuard (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) : Prop :=
  (∀ k ∈ J, betaFiniteBounds P p j.castSucc ≤ betaFiniteBounds P p k.castSucc) ∧
    betaCombPositiveCoordinate T.signature.dimension ε X.card <
      betaCombPositiveCoordinate T.signature.dimension ε (J.card+X.card)

/-- The comparison guard of a plane: the pivot has the greatest bound on `J`. -/
def planeGuard (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) : Prop :=
  (∀ k ∈ J, betaFiniteBounds P p k.castSucc ≤ betaFiniteBounds P p j.castSucc) ∧
    betaCombNegativeCoordinate T.signature.dimension ε X.card <
      betaCombNegativeCoordinate T.signature.dimension ε (J.card+X.card)

instance (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) :
    Decidable (T.lineGuard ε X J j) := by unfold lineGuard; infer_instance

instance (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) :
    Decidable (T.planeGuard ε X J j) := by unfold planeGuard; infer_instance

/-- The value of an atom, as a natural number (the old maximum starts at `0`). -/
def atomValue (A : BetaEulerAtom) : ℕ := (A.valueAt T).toNat

/-- The full row atom and the F2 atoms (all row subsets, all prefixes). -/
def f2Gain : ℕ :=
  (betaModelRows.powerset ×ˢ (univ : Finset (Fin 4 × Bool))).sup fun x =>
    if 4 ≤ T.signature.dimension then
      T.atomValue (betaLawF2Atom T.signature (betaRowLabels x.1 ∪ betaLawY T.signature x.2))
    else 0

/-- The F1 atoms. -/
def f1Gain : ℕ :=
  (betaModelRows.powerset ×ˢ ((univ : Finset (Fin 4 × Bool)) ×ˢ range 5)).sup fun x =>
    if 4 ≤ T.signature.dimension ∧
        x.2.2 ≤ betaFlatMeet T.signature (betaRowLabels x.1) (betaLawY T.signature x.2.1) then
      T.atomValue (betaLawF1Atom T.signature (betaRowLabels x.1) (betaLawY T.signature x.2.1) x.2.2)
    else 0

/-- The comb lines. -/
def lineGain : ℕ :=
  ((univ : Finset Bool) ×ˢ betaModelRows.powerset ×ˢ
      ((univ : Finset (Finset (Fin 3))) ×ˢ (univ : Finset (Fin 3)))).sup fun x =>
    if T.lineGuard x.1 x.2.1 x.2.2.1 x.2.2.2 then
      T.atomValue (betaLawLineAtom T.signature x.1 x.2.1 x.2.2.2)
    else 0

/-- The comb planes. -/
def planeGain : ℕ :=
  ((univ : Finset Bool) ×ˢ betaModelRows.powerset ×ˢ
      ((univ : Finset (Finset (Fin 3))) ×ˢ (univ : Finset (Fin 3)))).sup fun x =>
    if T.planeGuard x.1 x.2.1 x.2.2.1 x.2.2.2 then
      T.atomValue (betaLawPlaneAtom T.signature x.1 x.2.1 x.2.2.2)
    else 0

end BetaOrders

/-- The canonical type: the two sorts, as a witness that types exist.  Used only to state that
the law is not vacuous and in the regression check; the law itself quantifies over all types. -/
def BetaOrders.canonical (P : Parameters) (p : ℕ) : BetaOrders P p where
  cutOrder := betaFiniteCutOrder P p
  plusOrder := betaPlusOrder fun j => (betaFiniteBounds P p j : ℚ)
  cutOrder_perm := List.mergeSort_perm _ _
  cutOrder_sorted := by
    let f := betaFiniteCuts P p
    let le := fun i j : Fin 4 => decide (f i < f j ∨ (f i = f j ∧ i ≤ j))
    have ht (a b c : Fin 4) : le a b → le b c → le a c := by
      simp only [le, decide_eq_true_eq]
      omega
    have hl (a b : Fin 4) : (le a b || le b a) = true := by
      simp only [Bool.or_eq_true,le, decide_eq_true_eq]
      omega
    have h := ([0,1,2,3] : List (Fin 4)).pairwise_mergeSort (le := le) ht hl
    exact h.imp (by intro a b hab; simp only [le,f,decide_eq_true_eq] at hab; omega)
  plusOrder_perm := List.mergeSort_perm _ _
  plusOrder_sorted := by
    apply (betaPlusOrder_nondecreasing fun j => (betaFiniteBounds P p j : ℚ)).imp
    intro i j h
    change (betaFiniteBounds P p i.castSucc : ℚ) ≤ betaFiniteBounds P p j.castSucc at h
    exact_mod_cast h

namespace BetaOrders

variable {P : Parameters} {p : ℕ} (T : BetaOrders P p)

/-- The gain at the type `T`: the maximum of the values of the atom family. -/
def gain : ℕ :=
  max (max (T.atomValue (betaRowAtom T.signature 0 (fun _ => 0) (fun _ => 0) 0))
        (max T.f2Gain T.f1Gain))
    (max (max ((univ : Finset Bool).sup fun ε => T.atomValue (betaLawCombFullAtom T.signature ε))
            (T.atomValue (betaLawCombMinusAtom T.signature)))
      (max T.lineGain T.planeGain))

end BetaOrders

section

variable (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
  (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1)

include hn hg

private theorem betaLawAtomValue_le (A : BetaEulerAtom)
    (h : A.valueAt T ≤ (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ)) :
    T.atomValue A ≤ finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker :=
  Int.toNat_le.mpr h

theorem betaLawF2Gain_le :
    T.f2Gain ≤ finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker := by
  unfold BetaOrders.f2Gain
  apply Finset.sup_le
  intro x _
  split_ifs with hd
  · exact betaLawAtomValue_le P T hn hg _ (betaLawF2 P T hn hg hd _)
  · exact Nat.zero_le _

theorem betaLawF1Gain_le :
    T.f1Gain ≤ finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker := by
  unfold BetaOrders.f1Gain
  apply Finset.sup_le
  intro x _
  split_ifs with hd
  · exact betaLawAtomValue_le P T hn hg _ (betaLawF1 P T hn hg hd.1 _ _ _ hd.2)
  · exact Nat.zero_le _

theorem betaLawLineGain_le :
    T.lineGain ≤ finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker := by
  unfold BetaOrders.lineGain
  apply Finset.sup_le
  intro x _
  split_ifs with hd
  · exact betaLawAtomValue_le P T hn hg _
      (betaLawCombLine_atom P T hn hg x.1 x.2.1 x.2.2.1 x.2.2.2 hd.1 hd.2)
  · exact Nat.zero_le _

theorem betaLawPlaneGain_le :
    T.planeGain ≤ finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker := by
  unfold BetaOrders.planeGain
  apply Finset.sup_le
  intro x _
  split_ifs with hd
  · exact betaLawAtomValue_le P T hn hg _
      (betaLawCombPlane_atom P T hn hg x.1 x.2.1 x.2.2.1 x.2.2.2 hd.1 hd.2)
  · exact Nat.zero_le _

/-- Every member of the atom family is a lower bound of the actual corank. -/
theorem betaLawGain_le_corank :
    T.gain ≤ finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker := by
  unfold BetaOrders.gain
  refine max_le (max_le ?_ (max_le (betaLawF2Gain_le P T hn hg) (betaLawF1Gain_le P T hn hg)))
    (max_le (max_le ?_ ?_) (max_le (betaLawLineGain_le P T hn hg) (betaLawPlaneGain_le P T hn hg)))
  · exact betaLawAtomValue_le P T hn hg _ (betaLawFullAtom P T hn hg)
  · apply Finset.sup_le
    intro ε _
    exact betaLawAtomValue_le P T hn hg _ (betaLawCombFull_atom P T hn hg ε)
  · exact betaLawAtomValue_le P T hn hg _ (betaLawCombMinus_atom P T hn hg)

end

variable {p : ℕ} [Fact p.Prime]

/-- The gain lowers the valuation of the formal pencil: `-2n + gain ≤ v_p(det)`.  This is the
three-line argument of `betaRawGaussMatrix_atom` (corank, then the first digit), with the fold
over the generated list replaced by the gain of the explicit family. -/
theorem betaLawGaussGain (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1)
    (hn : p ≤ (betaParametersAt S N).n 1) (T : BetaOrders (betaParametersAt S N) p) :
    let P := betaParametersAt S N
    ((-2*(P.n 1 : ℤ) + (T.gain : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (betaRawGaussMatrix p S N).det := by
  let P := betaParametersAt S N
  have h := (betaLawGain_le_corank P T hn hg).trans (betaActualPool_corank_le S N hp₂ hH hg hn)
  have h' : T.gain ≤ P.n 1-betaFiniteRank S N p := by
    change _ ≤ P.n 1-(betaDigitMatrix S N p).rank at h
    simpa only [betaFiniteRank,betaDigitMatrix_eq S N hp₂ hH] using h
  apply le_trans _ (betaRawGaussMatrix_digit S N hp₂ hH)
  rw [WithTop.coe_le_coe]
  have hZ : (T.gain : ℤ) ≤ ((P.n 1-betaFiniteRank S N p : ℕ) : ℤ) := by
    exact_mod_cast h'
  change -2*(P.n 1 : ℤ)+(T.gain : ℤ) ≤
    ((P.n 1-betaFiniteRank S N p : ℕ) : ℤ)-2*(P.n 1 : ℤ)
  linarith only [hZ]

end

end CatalanCore.Uniform.Content.Generic.UR
