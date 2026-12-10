module

public import CatalanCore.Uniform.Content.Generic.UR.BetaTypeGuards

/-! # Beta template: the atom family and its expressions (BT-atom, BT-piv, BT-gain)

Design §2.3.  `betaAtomExpr S π A` is the affine expression `c·p + Σ w_i len_i + Σ v_j bound_j`
of a Euler atom `A` at the cut order `π`; BT-atom: its discrete value is `A.valueAt T`.  The
family of atoms of the law is indexed by the fixed finite index set `BetaAtomIdx`
(`betaAllIdx`, 64 row subsets, 8 prefixes, 5 ranks, 2 signs, 8 plus subsets, 3 pivots), filtered
by the static admission `betaAdmit D`, a function of the type `D = (d, π, σ)` only.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- The affine expression `a n + b p + c`. -/
def betaAff (a b c : ℚ) : GExpr := .affine (betaC a) (betaC b) (betaC c)

/-- The signed residue `p·u + ε·(a_κ mod p)` as an expression. -/
def betaScE (S : BetaScheme) (c : BetaSC) : GExpr :=
  .add (betaAff 0 c.u 0) (.scale c.ε (betaRes S c.κ))

def betaCutE (S : BetaScheme) (j : Fin 4) : GExpr := betaRes S (Fin.castLE (by norm_num) j)

/-- The `k`th endpoint: `0`, the cuts in the order `π`, `p`. -/
def betaEndE (S : BetaScheme) (π : List (Fin 4)) (k : ℕ) : GExpr :=
  if k = 0 then betaZeroE else if k = 5 then betaAff 0 1 0 else betaCutE S (π[k - 1]?.getD 0)

def betaLenE (S : BetaScheme) (π : List (Fin 4)) (i : Fin 5) : GExpr :=
  .add (betaEndE S π (i.val + 1)) (.scale (-1) (betaEndE S π i.val))

/-- The four bounds: three plus bounds and the minus bound `p - (p-1)/2 = (p+1)/2`. -/
def betaBoundE (S : BetaScheme) : Fin 4 → GExpr :=
  ![betaScE S (betaPlusSC 0), betaScE S (betaPlusSC 1), betaScE S (betaPlusSC 2),
    betaAff 0 (1 / 2) (1 / 2)]

def betaSumE (l : List GExpr) : GExpr := l.foldr .add betaZeroE

/-- The expression of a Euler atom at the cut order `π`. -/
def betaAtomExpr (S : BetaScheme) (π : List (Fin 4)) (A : BetaEulerAtom) : GExpr :=
  betaSumE (betaAff 0 (A.constant : ℚ) 0 ::
    (List.ofFn fun i : Fin 5 => GExpr.scale (A.lengthWeight i : ℚ) (betaLenE S π i)) ++
    (List.ofFn fun j : Fin 4 => GExpr.scale (A.boundWeight j : ℚ) (betaBoundE S j)))

theorem betaSumE_disc (env : List ℤ) (n p : ℕ) (l : List GExpr) :
    (betaSumE l).discAt env n p = (l.map fun e => e.discAt env n p).sum := by
  induction l with
  | nil => simp [betaSumE, betaZeroE, GExpr.discAt, betaC, Coeff.eval, ICoeff.eval]
  | cons a l ih =>
    simp only [betaSumE, List.foldr_cons, GExpr.discAt, List.map_cons, List.sum_cons]
    rw [← betaSumE]
    rw [ih]

theorem betaAff_disc (env : List ℤ) (n p : ℕ) (a b c : ℚ) :
    (betaAff a b c).discAt env n p = (a : ℝ) * n + (b : ℝ) * p + (c : ℝ) := by
  simp [betaAff, GExpr.discAt, betaC, Coeff.eval, ICoeff.eval]

section

variable (S : BetaScheme) {n p : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) (hp : p.Prime)
  (hp2 : p ≠ 2)

include hcov hI hp hp2

theorem betaScE_disc (env : List ℤ) (c : BetaSC) :
    (betaScE S c).discAt env n p = (c.val (betaParametersAt S n) p : ℝ) := by
  simp only [betaScE, GExpr.discAt, betaRes_disc S hcov hI hp hp2, betaAff_disc, BetaSC.val]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Rat.cast_intCast]
  ring

theorem betaCutE_disc (env : List ℤ) (j : Fin 4) :
    (betaCutE S j).discAt env n p = (betaFiniteCuts (betaParametersAt S n) p j : ℝ) := by
  unfold betaCutE
  rw [betaRes_disc S hcov hI hp hp2]
  fin_cases j <;> simp [betaNum, betaFiniteCuts]

theorem betaEndE_disc (env : List ℤ) (T : BetaOrders (betaParametersAt S n) p) (k : Fin 6) :
    (betaEndE S T.cutOrder k.val).discAt env n p = (T.endAt k : ℝ) := by
  have hl := T.cutOrder_perm.length_eq
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    subst hk
    simp [betaEndE, betaZeroE, GExpr.discAt, Coeff.eval, ICoeff.eval, BetaOrders.endAt_zero]
  by_cases h5 : k.val = 5
  · have hk : k = 5 := Fin.ext h5
    subst hk
    simp [betaEndE, betaAff_disc, BetaOrders.endAt_last]
  · have hk : k.val - 1 < 4 := by have := k.isLt; omega
    have hk' : (⟨k.val - 1 + 1, by omega⟩ : Fin 6) = k := Fin.ext (by simp only; omega)
    have h : T.endAt k = betaFiniteCuts (betaParametersAt S n) p
        (T.cutOrder[k.val - 1]'(by rw [hl]; exact hk)) := by
      have e : T.endAt k = T.endAt ⟨k.val - 1 + 1, by omega⟩ := by rw [hk']
      rw [e]; exact T.endAt_atCut ⟨k.val - 1, hk⟩
    simp only [betaEndE, if_neg h0, if_neg h5]
    rw [betaCutE_disc S hcov hI hp hp2, List.getElem?_eq_getElem (by rw [hl]; exact hk)]
    simp only [Option.getD_some]
    exact_mod_cast h.symm

theorem betaLenE_disc (env : List ℤ) (T : BetaOrders (betaParametersAt S n) p) (i : Fin 5) :
    (betaLenE S T.cutOrder i).discAt env n p = (T.length i : ℝ) := by
  have h1 := betaEndE_disc S hcov hI hp hp2 env T i.succ
  have h0 := betaEndE_disc S hcov hI hp hp2 env T i.castSucc
  simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h0
  simp only [betaLenE, GExpr.discAt, h1, h0]
  rw [BetaOrders.length_eq, Nat.cast_sub (T.endAt_mono hp.pos (Fin.castSucc_le_succ i))]
  ring

theorem betaBoundE_disc (env : List ℤ) (j : Fin 4) :
    (betaBoundE S j).discAt env n p = (betaFiniteBounds (betaParametersAt S n) p j : ℝ) := by
  have hm := betaHalf_cast hp hp2
  have hmle : (p - 1) / 2 ≤ p := by omega
  fin_cases j
  · simpa [betaBoundE, betaScE_disc S hcov hI hp hp2, betaPlusSC_val _ hp.pos] using
      congrArg (fun z : ℤ => (z : ℝ)) (betaPlusSC_val (betaParametersAt S n) hp.pos 0)
  · simpa [betaBoundE, betaScE_disc S hcov hI hp hp2] using
      congrArg (fun z : ℤ => (z : ℝ)) (betaPlusSC_val (betaParametersAt S n) hp.pos 1)
  · simpa [betaBoundE, betaScE_disc S hcov hI hp hp2] using
      congrArg (fun z : ℤ => (z : ℝ)) (betaPlusSC_val (betaParametersAt S n) hp.pos 2)
  · have e : betaBoundE S 3 = betaAff 0 (1 / 2) (1 / 2) := rfl
    show (betaBoundE S 3).discAt env n p = ((betaFiniteBounds (betaParametersAt S n) p 3 : ℕ) : ℝ)
    rw [e, betaAff_disc]
    simp [betaFiniteBounds, Nat.cast_sub hmle, hm]
    ring

/-- BT-atom: the discrete value of the atom expression is the finite value of the atom. -/
theorem betaAtomExpr_disc (env : List ℤ) (T : BetaOrders (betaParametersAt S n) p)
    (A : BetaEulerAtom) :
    (betaAtomExpr S T.cutOrder A).discAt env n p = ((A.valueAt T : ℤ) : ℝ) := by
  unfold betaAtomExpr
  rw [betaSumE_disc]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append,
    List.sum_ofFn, Function.comp_def, GExpr.discAt, betaLenE_disc S hcov hI hp hp2,
    betaBoundE_disc S hcov hI hp hp2, betaAff_disc]
  unfold BetaEulerAtom.valueAt
  push_cast
  simp only [Rat.cast_intCast, mul_zero, zero_mul, zero_add, add_zero]
  ring

end


/-! ### The index family of the law -/

inductive BetaAtomIdx
  | full
  | f2 (X : Finset BetaModelRow) (i : Fin 4) (m : Bool)
  | f1 (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (r : ℕ)
  | combFull (ε : Bool)
  | combMinus
  | line (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
  | plane (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)

/-- The atom of an index, verbatim from the law. -/
def betaIdxAtom (D : BetaAtomSignature) : BetaAtomIdx → BetaEulerAtom
  | .full => betaRowAtom D 0 (fun _ => 0) (fun _ => 0) 0
  | .f2 X i m => betaLawF2Atom D (betaRowLabels X ∪ betaLawY D (i, m))
  | .f1 X i m r => betaLawF1Atom D (betaRowLabels X) (betaLawY D (i, m)) r
  | .combFull ε => betaLawCombFullAtom D ε
  | .combMinus => betaLawCombMinusAtom D
  | .line ε X _ j => betaLawLineAtom D ε X j
  | .plane ε X _ j => betaLawPlaneAtom D ε X j

/-- Static admission, a function of the type `D = (d, π, σ)` only: the law's guards, with the
pivot of a line (plane) the `σ`-first (`σ`-last) element of `J`. -/
def betaAdmit (D : BetaAtomSignature) : BetaAtomIdx → Prop
  | .full => True
  | .f2 _ _ _ => 4 ≤ D.dimension
  | .f1 X i m r => 4 ≤ D.dimension ∧ r < 5 ∧
      r ≤ betaFlatMeet D (betaRowLabels X) (betaLawY D (i, m))
  | .combFull _ => True
  | .combMinus => True
  | .line ε X J j => j ∈ J ∧ (∀ k ∈ J, D.plusOrder.idxOf j ≤ D.plusOrder.idxOf k) ∧
      betaCombPositiveCoordinate D.dimension ε X.card <
        betaCombPositiveCoordinate D.dimension ε (J.card + X.card)
  | .plane ε X J j => j ∈ J ∧ (∀ k ∈ J, D.plusOrder.idxOf k ≤ D.plusOrder.idxOf j) ∧
      betaCombNegativeCoordinate D.dimension ε X.card <
        betaCombNegativeCoordinate D.dimension ε (J.card + X.card)

instance (D : BetaAtomSignature) : DecidablePred (betaAdmit D) := fun a => by
  cases a <;> unfold betaAdmit <;> infer_instance

def betaSubsets3 : List (Finset (Fin 3)) := ([0, 1, 2] : List (Fin 3)).sublists.map List.toFinset

def betaImList : List (Fin 4 × Bool) :=
  [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (3, false), (3, true)]

/-- The fixed enumeration of the index set (64 row subsets, 8 prefixes, 5 ranks, 2 signs,
8 plus subsets, 3 pivots). -/
def betaAllIdx : List BetaAtomIdx :=
  BetaAtomIdx.full ::
    (betaRowSubsets.flatMap fun X => betaImList.map fun im => BetaAtomIdx.f2 X im.1 im.2) ++
    (betaRowSubsets.flatMap fun X => betaImList.flatMap fun im =>
      (List.range 5).map fun r => BetaAtomIdx.f1 X im.1 im.2 r) ++
    [BetaAtomIdx.combFull false, BetaAtomIdx.combFull true, BetaAtomIdx.combMinus] ++
    ([false, true].flatMap fun ε => betaRowSubsets.flatMap fun X => betaSubsets3.flatMap fun J =>
      ([0, 1, 2] : List (Fin 3)).map fun j => BetaAtomIdx.line ε X J j) ++
    ([false, true].flatMap fun ε => betaRowSubsets.flatMap fun X => betaSubsets3.flatMap fun J =>
      ([0, 1, 2] : List (Fin 3)).map fun j => BetaAtomIdx.plane ε X J j)

/-- The law's atom family at the type `D`, as a list of indices. -/
def betaFamilyIdx (D : BetaAtomSignature) : List BetaAtomIdx :=
  betaAllIdx.filter fun a => decide (betaAdmit D a)

/-- The gain expression at the type `(d, π, σ)`: the maximum of `0` and the atom expressions. -/
def betaGainExpr (S : BetaScheme) (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) : GExpr :=
  let D : BetaAtomSignature := ⟨d, betaActiveAfter π, σ⟩
  (betaFamilyIdx D).foldr (fun a acc => .max (betaAtomExpr S π (betaIdxAtom D a)) acc) betaZeroE

theorem betaRowSubsets_mem (X : Finset BetaModelRow) : X ∈ betaRowSubsets := by
  unfold betaRowSubsets
  rw [List.mem_map]
  refine ⟨([BetaModelRow.a, .l₁, .l₂, .b, .h₁, .h₂] : List BetaModelRow).filter (· ∈ X), ?_, ?_⟩
  · exact List.mem_sublists.mpr (List.filter_sublist)
  · ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      cases x <;> simp

theorem betaSubsets3_mem (J : Finset (Fin 3)) : J ∈ betaSubsets3 := by
  unfold betaSubsets3
  rw [List.mem_map]
  refine ⟨([0, 1, 2] : List (Fin 3)).filter (· ∈ J), ?_, ?_⟩
  · exact List.mem_sublists.mpr (List.filter_sublist)
  · ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      fin_cases x <;> simp

theorem betaImList_mem (x : Fin 4 × Bool) : x ∈ betaImList := by
  revert x
  decide

theorem mem_betaFamilyIdx (D : BetaAtomSignature) (a : BetaAtomIdx) :
    a ∈ betaFamilyIdx D ↔ a ∈ betaAllIdx ∧ betaAdmit D a := by
  simp [betaFamilyIdx]


/-! ### Membership in the enumeration -/

theorem f2_mem_all (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) :
    BetaAtomIdx.f2 X i m ∈ betaAllIdx := by
  have h1 := betaRowSubsets_mem X
  have h2 := betaImList_mem (i, m)
  cases m <;> simp [betaAllIdx] <;> aesop

theorem f1_mem_all (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (r : ℕ) (hr : r < 5) :
    BetaAtomIdx.f1 X i m r ∈ betaAllIdx := by
  have h1 := betaRowSubsets_mem X
  have h2 := betaImList_mem (i, m)
  cases m <;> simp [betaAllIdx, hr] <;> aesop

theorem line_mem_all (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) :
    BetaAtomIdx.line ε X J j ∈ betaAllIdx := by
  have h1 := betaRowSubsets_mem X
  have h2 := betaSubsets3_mem J
  have h1 := betaRowSubsets_mem X
  have h2 := betaSubsets3_mem J
  cases ε <;> fin_cases j <;> simp [betaAllIdx] <;> aesop

theorem plane_mem_all (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) :
    BetaAtomIdx.plane ε X J j ∈ betaAllIdx := by
  have h1 := betaRowSubsets_mem X
  have h2 := betaSubsets3_mem J
  have h1 := betaRowSubsets_mem X
  have h2 := betaSubsets3_mem J
  cases ε <;> fin_cases j <;> simp [betaAllIdx] <;> aesop

/-! ### The maximum over a list -/

def maxFold {α : Type} (f : α → ℤ) (l : List α) : ℤ :=
  l.foldr (fun a acc => max (f a) acc) 0

theorem maxFold_nonneg {α : Type} (f : α → ℤ) (l : List α) : 0 ≤ maxFold f l := by
  induction l with
  | nil => simp [maxFold]
  | cons a l ih => simp only [maxFold, List.foldr_cons] at ih ⊢; exact le_max_of_le_right ih

theorem le_maxFold {α : Type} (f : α → ℤ) {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ maxFold f l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    simp only [maxFold, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem maxFold_le {α : Type} (f : α → ℤ) {l : List α} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ a ∈ l, f a ≤ B) : maxFold f l ≤ B := by
  induction l with
  | nil => simpa [maxFold] using hB
  | cons b l ih =>
    simp only [maxFold, List.foldr_cons]
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-! ### The combinatorics of the gain at a type -/

section

variable {P : Parameters} {p : ℕ} (T : BetaOrders P p)

theorem plus_bound_le {j k : Fin 3} (h : T.plusOrder.idxOf j ≤ T.plusOrder.idxOf k) :
    betaFiniteBounds P p j.castSucc ≤ betaFiniteBounds P p k.castSucc := by
  have hj : j ∈ T.plusOrder := betaLawPlusOrder_mem_all _ T.plusOrder_perm j
  have hk : k ∈ T.plusOrder := betaLawPlusOrder_mem_all _ T.plusOrder_perm k
  have hjl : T.plusOrder.idxOf j < T.plusOrder.length := List.idxOf_lt_length_iff.mpr hj
  have hkl : T.plusOrder.idxOf k < T.plusOrder.length := List.idxOf_lt_length_iff.mpr hk
  rcases h.lt_or_eq with hlt | heq
  · have := List.pairwise_iff_getElem.mp T.plusOrder_sorted _ _ hjl hkl hlt
    simpa [List.getElem_idxOf] using this
  · have e1 := List.getElem_idxOf hjl
    have e2 := List.getElem_idxOf hkl
    have : j = k := by
      rw [← e1, ← e2]
      congr 1
    rw [this]

theorem val_le_of_atom {A : BetaEulerAtom} {N : ℕ} (h : T.atomValue A ≤ N) :
    A.valueAt T ≤ (N : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast h)

theorem line_shift (D : BetaAtomSignature) (ε : Bool) (X : Finset BetaModelRow) (j j' : Fin 3) :
    (betaLawLineAtom D ε X j).valueAt T + (betaFiniteBounds P p j'.castSucc : ℤ) =
      (betaLawLineAtom D ε X j').valueAt T + (betaFiniteBounds P p j.castSucc : ℤ) := by
  unfold BetaEulerAtom.valueAt betaLawLineAtom betaCombAtom
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem plane_shift (D : BetaAtomSignature) (ε : Bool) (X : Finset BetaModelRow) (j j' : Fin 3) :
    (betaLawPlaneAtom D ε X j).valueAt T + (betaFiniteBounds P p j.castSucc : ℤ) =
      (betaLawPlaneAtom D ε X j').valueAt T + (betaFiniteBounds P p j'.castSucc : ℤ) := by
  unfold BetaEulerAtom.valueAt betaLawPlaneAtom betaCombAtom
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring


theorem le_sup_of_mem' {β : Type} (s : Finset β) (F : β → ℕ) (b : β) (hb : b ∈ s) {a : ℕ}
    (h : a ≤ F b) : a ≤ s.sup F := h.trans (Finset.le_sup hb)

theorem gain_full : T.atomValue (betaRowAtom T.signature 0 (fun _ => 0) (fun _ => 0) 0) ≤ T.gain := by
  unfold BetaOrders.gain
  exact le_max_of_le_left (le_max_left _ _)

theorem gain_f2 (X : Finset BetaModelRow) (i : Fin 4) (m : Bool)
    (hd : 4 ≤ T.signature.dimension) :
    T.atomValue (betaLawF2Atom T.signature (betaRowLabels X ∪ betaLawY T.signature (i, m))) ≤
      T.gain := by
  have h : T.atomValue (betaLawF2Atom T.signature (betaRowLabels X ∪ betaLawY T.signature (i, m))) ≤
      T.f2Gain := by
    unfold BetaOrders.f2Gain
    refine le_sup_of_mem' _ _ (X, (i, m)) ?_ (by simp [hd])
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, and_true]
    exact fun x _ => betaModelRows_mem x
  unfold BetaOrders.gain
  exact h.trans (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))

theorem gain_f1 (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (r : ℕ) (hr : r < 5)
    (hd : 4 ≤ T.signature.dimension)
    (hm : r ≤ betaFlatMeet T.signature (betaRowLabels X) (betaLawY T.signature (i, m))) :
    T.atomValue (betaLawF1Atom T.signature (betaRowLabels X) (betaLawY T.signature (i, m)) r) ≤
      T.gain := by
  have h : T.atomValue (betaLawF1Atom T.signature (betaRowLabels X) (betaLawY T.signature (i, m)) r) ≤
      T.f1Gain := by
    unfold BetaOrders.f1Gain
    refine le_sup_of_mem' _ _ (X, ((i, m), r)) ?_ (by simp [hd, hm])
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun x _ => betaModelRows_mem x, hr⟩
  unfold BetaOrders.gain
  exact h.trans (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))

theorem gain_combFull (ε : Bool) : T.atomValue (betaLawCombFullAtom T.signature ε) ≤ T.gain := by
  unfold BetaOrders.gain
  exact (Finset.le_sup (f := fun ε => T.atomValue (betaLawCombFullAtom T.signature ε))
    (Finset.mem_univ ε)).trans
    (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))

theorem gain_combMinus : T.atomValue (betaLawCombMinusAtom T.signature) ≤ T.gain := by
  unfold BetaOrders.gain
  exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))

theorem gain_line (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hg : T.lineGuard ε X J j) : T.atomValue (betaLawLineAtom T.signature ε X j) ≤ T.gain := by
  have h : T.atomValue (betaLawLineAtom T.signature ε X j) ≤ T.lineGain := by
    unfold BetaOrders.lineGain
    refine le_sup_of_mem' _ _ (ε, (X, (J, j))) ?_ (by simp [hg])
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, true_and, and_true]
    exact fun x _ => betaModelRows_mem x
  unfold BetaOrders.gain
  exact h.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

theorem gain_plane (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hg : T.planeGuard ε X J j) : T.atomValue (betaLawPlaneAtom T.signature ε X j) ≤ T.gain := by
  have h : T.atomValue (betaLawPlaneAtom T.signature ε X j) ≤ T.planeGain := by
    unfold BetaOrders.planeGain
    refine le_sup_of_mem' _ _ (ε, (X, (J, j))) ?_ (by simp [hg])
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, true_and, and_true]
    exact fun x _ => betaModelRows_mem x
  unfold BetaOrders.gain
  exact h.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

/-- (A) every admitted atom of the family is below the gain. -/
theorem family_val_le_gain (a : BetaAtomIdx) (ha : betaAdmit T.signature a) :
    (betaIdxAtom T.signature a).valueAt T ≤ (T.gain : ℤ) := by
  cases a with
  | full => exact val_le_of_atom T (gain_full T)
  | f2 X i m => exact val_le_of_atom T (gain_f2 T X i m ha)
  | f1 X i m r => exact val_le_of_atom T (gain_f1 T X i m r ha.2.1 ha.1 ha.2.2)
  | combFull ε => exact val_le_of_atom T (gain_combFull T ε)
  | combMinus => exact val_le_of_atom T (gain_combMinus T)
  | line ε X J j =>
    refine val_le_of_atom T (gain_line T ε X J j ⟨fun k hk => plus_bound_le T (ha.2.1 k hk), ha.2.2⟩)
  | plane ε X J j =>
    refine val_le_of_atom T (gain_plane T ε X J j ⟨fun k hk => plus_bound_le T (ha.2.1 k hk), ha.2.2⟩)

/-- BT-piv (line): a law line atom is dominated by the line atom at the `σ`-first pivot. -/
theorem line_pivot (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hg : T.lineGuard ε X J j) :
    ∃ j0, betaAdmit T.signature (.line ε X J j0) ∧
      (betaLawLineAtom T.signature ε X j).valueAt T ≤
        (betaLawLineAtom T.signature ε X j0).valueAt T := by
  have hne : J.Nonempty := by
    rcases J.eq_empty_or_nonempty with h | h
    · have := hg.2
      subst h
      simp at this
    · exact h
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image J (fun k => T.plusOrder.idxOf k) hne
  refine ⟨j0, ⟨hj0, hmin, hg.2⟩, ?_⟩
  have h1 := line_shift T T.signature ε X j j0
  have h2 := hg.1 j0 hj0
  omega

theorem plane_pivot (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hg : T.planeGuard ε X J j) :
    ∃ j0, betaAdmit T.signature (.plane ε X J j0) ∧
      (betaLawPlaneAtom T.signature ε X j).valueAt T ≤
        (betaLawPlaneAtom T.signature ε X j0).valueAt T := by
  have hne : J.Nonempty := by
    rcases J.eq_empty_or_nonempty with h | h
    · have := hg.2
      subst h
      simp at this
    · exact h
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image J (fun k => T.plusOrder.idxOf k) hne
  refine ⟨j0, ⟨hj0, hmax, hg.2⟩, ?_⟩
  have h1 := plane_shift T T.signature ε X j j0
  have h2 := hg.1 j0 hj0
  omega


/-- (B) the gain is at most the maximum over the family. -/
theorem gain_le_maxFold :
    T.gain ≤ (maxFold (fun a => (betaIdxAtom T.signature a).valueAt T)
      (betaFamilyIdx T.signature)).toNat := by
  have key : ∀ a ∈ betaFamilyIdx T.signature, T.atomValue (betaIdxAtom T.signature a) ≤
      (maxFold (fun a => (betaIdxAtom T.signature a).valueAt T)
        (betaFamilyIdx T.signature)).toNat :=
    fun a ha => Int.toNat_le_toNat (le_maxFold _ ha)
  have mem : ∀ a, a ∈ betaAllIdx → betaAdmit T.signature a → a ∈ betaFamilyIdx T.signature :=
    fun a h1 h2 => (mem_betaFamilyIdx _ _).mpr ⟨h1, h2⟩
  unfold BetaOrders.gain
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact key .full (mem _ (by simp [betaAllIdx]) trivial)
  · unfold BetaOrders.f2Gain
    apply Finset.sup_le
    intro x _
    split_ifs with hd
    · exact key (.f2 x.1 x.2.1 x.2.2) (mem _ (f2_mem_all _ _ _) hd)
    · exact Nat.zero_le _
  · unfold BetaOrders.f1Gain
    apply Finset.sup_le
    intro x hx
    split_ifs with hd
    · have hr : x.2.2 < 5 := by
        simp only [Finset.mem_product, Finset.mem_range] at hx
        exact hx.2.2
      exact key (.f1 x.1 x.2.1.1 x.2.1.2 x.2.2) (mem _ (f1_mem_all _ _ _ _ hr) ⟨hd.1, hr, hd.2⟩)
    · exact Nat.zero_le _
  · apply Finset.sup_le
    intro ε _
    exact key (.combFull ε) (mem _ (by cases ε <;> simp [betaAllIdx]) trivial)
  · exact key .combMinus (mem _ (by simp [betaAllIdx]) trivial)
  · unfold BetaOrders.lineGain
    apply Finset.sup_le
    intro x _
    split_ifs with hg
    · obtain ⟨j0, hadm, hle⟩ := line_pivot T x.1 x.2.1 x.2.2.1 x.2.2.2 hg
      exact (Int.toNat_le_toNat hle).trans
        (key (.line x.1 x.2.1 x.2.2.1 j0) (mem _ (line_mem_all _ _ _ _) hadm))
    · exact Nat.zero_le _
  · unfold BetaOrders.planeGain
    apply Finset.sup_le
    intro x _
    split_ifs with hg
    · obtain ⟨j0, hadm, hle⟩ := plane_pivot T x.1 x.2.1 x.2.2.1 x.2.2.2 hg
      exact (Int.toNat_le_toNat hle).trans
        (key (.plane x.1 x.2.1 x.2.2.1 j0) (mem _ (plane_mem_all _ _ _ _) hadm))
    · exact Nat.zero_le _

/-- BT-gain, combinatorial form: the gain is the maximum of `0` and the values of the family. -/
theorem gain_eq_maxFold :
    ((T.gain : ℕ) : ℤ) = maxFold (fun a => (betaIdxAtom T.signature a).valueAt T)
      (betaFamilyIdx T.signature) := by
  have h0 := maxFold_nonneg (fun a => (betaIdxAtom T.signature a).valueAt T)
    (betaFamilyIdx T.signature)
  have hA : maxFold (fun a => (betaIdxAtom T.signature a).valueAt T)
      (betaFamilyIdx T.signature) ≤ (T.gain : ℤ) :=
    maxFold_le _ (Int.natCast_nonneg _) fun a ha =>
      family_val_le_gain T a ((mem_betaFamilyIdx _ _).mp ha).2
  have hB := gain_le_maxFold T
  have : (T.gain : ℤ) ≤ ((maxFold (fun a => (betaIdxAtom T.signature a).valueAt T)
      (betaFamilyIdx T.signature)).toNat : ℤ) := by exact_mod_cast hB
  rw [Int.toNat_of_nonneg h0] at this
  exact le_antisymm this hA

end


theorem betaZeroE_disc (env : List ℤ) (n p : ℕ) : betaZeroE.discAt env n p = 0 := by
  simp [betaZeroE, GExpr.discAt, Coeff.eval, ICoeff.eval]

theorem foldr_max_disc {α : Type} (env : List ℤ) (n p : ℕ) (e : α → GExpr) (v : α → ℝ)
    (hv : ∀ a, (e a).discAt env n p = v a) (l : List α) :
    (l.foldr (fun a acc => GExpr.max (e a) acc) betaZeroE).discAt env n p =
      l.foldr (fun a acc => max (v a) acc) 0 := by
  induction l with
  | nil => simp [betaZeroE_disc]
  | cons a l ih => simp only [List.foldr_cons, GExpr.discAt, hv, ih]

theorem cast_maxFold {α : Type} (V : α → ℤ) (l : List α) :
    ((maxFold V l : ℤ) : ℝ) = l.foldr (fun a acc => max ((V a : ℤ) : ℝ) acc) 0 := by
  induction l with
  | nil => simp [maxFold]
  | cons a l ih =>
    simp only [maxFold, List.foldr_cons] at ih ⊢
    rw [Int.cast_max, ih]

section

variable (S : BetaScheme) {n p : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) (hp : p.Prime)
  (hp2 : p ≠ 2)

include hcov hI hp hp2

/-- BT-gain: the gain expression at the type `T` has the discrete value `T.gain`. -/
theorem betaGainExpr_disc (env : List ℤ) (T : BetaOrders (betaParametersAt S n) p) :
    (betaGainExpr S T.signature.dimension T.cutOrder T.plusOrder).discAt env n p =
      (T.gain : ℝ) := by
  have h := gain_eq_maxFold T
  have hg : ((T.gain : ℕ) : ℝ) = ((maxFold (fun a => (betaIdxAtom T.signature a).valueAt T)
      (betaFamilyIdx T.signature) : ℤ) : ℝ) := by
    rw [← h]; simp
  rw [hg, cast_maxFold]
  exact foldr_max_disc env n p _ (fun a => (((betaIdxAtom T.signature a).valueAt T : ℤ) : ℝ))
    (fun a => betaAtomExpr_disc S hcov hI hp hp2 env T _) _

end

end

end CatalanCore.Uniform.Content.Generic.UR
