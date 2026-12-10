module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFullRead
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPacketPrefixes
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowBounds
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowFormula
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sort

/-! # Beta law, orders (CB01)

The cut order and the plus order of a Beta type are *data of the type* `(d₀, π, σ)`: any two
orders `π` of the four cuts and `σ` of the three plus bounds that sort them.  This module
restates the partition, plus-order and packet-prefix facts of `RowBetaFinitePartition`,
`RowBetaPlusOrder`, `RowBetaPacketPrefixes` and `RowBetaRowFormula` over arbitrary such orders;
the proofs only use "sorted permutation".  Nothing here refers to a `mergeSort`.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

/-- The type data `(π, σ)`: `π` sorts the four cuts, `σ` sorts the three plus bounds. -/
structure BetaOrders (P : Parameters) (p : ℕ) where
  cutOrder : List (Fin 4)
  plusOrder : List (Fin 3)
  cutOrder_perm : cutOrder.Perm [0,1,2,3]
  cutOrder_sorted : cutOrder.Pairwise (fun i j => betaFiniteCuts P p i ≤ betaFiniteCuts P p j)
  plusOrder_perm : plusOrder.Perm [0,1,2]
  plusOrder_sorted : plusOrder.Pairwise
    (fun i j => betaFiniteBounds P p i.castSucc ≤ betaFiniteBounds P p j.castSucc)

theorem betaLawCut_lt (P : Parameters) {p : ℕ} (hp : 0 < p) (j : Fin 4) :
    betaFiniteCuts P p j < p := by
  fin_cases j <;> simp [betaFiniteCuts, Nat.mod_lt _ hp]

namespace BetaOrders

variable {P : Parameters} {p : ℕ} (T : BetaOrders P p)

/-- The six endpoints: `0`, the cuts in the order `π`, `p`. -/
def endpoints : List ℕ := [0] ++ T.cutOrder.map (betaFiniteCuts P p) ++ [p]

/-- The five interval lengths. -/
def length (i : Fin 5) : ℕ :=
  T.endpoints[i.val + 1]?.getD p - T.endpoints[i.val]?.getD 0

/-- The signature of the type (dimension, active sets, plus order). -/
def signature : BetaAtomSignature :=
  ⟨(betaFiniteChiZero P p + 3).toNat, betaActiveAfter T.cutOrder, T.plusOrder⟩

theorem signature_dimension : T.signature.dimension = (betaFiniteSignature P p).dimension := rfl

theorem signature_active (i : Fin 5) : T.signature.active i = betaActiveAfter T.cutOrder i := rfl

theorem signature_plusOrder : T.signature.plusOrder = T.plusOrder := rfl

theorem endpoints_sorted (hp : 0 < p) : T.endpoints.Pairwise (· ≤ ·) := by
  unfold endpoints
  rw [List.append_assoc]
  apply List.Pairwise.cons
  · simp
  · change (T.cutOrder.map (betaFiniteCuts P p) ++ [p]).Pairwise (· ≤ ·)
    rw [List.pairwise_append]
    refine ⟨?_,by simp,?_⟩
    · rw [List.pairwise_map]
      exact T.cutOrder_sorted
    · intro x hx y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      have hy' : y = p := by simpa using hy
      exact hy' ▸ (betaLawCut_lt P hp j).le

theorem endpoints_length : T.endpoints.length = 6 := by
  simp [endpoints,T.cutOrder_perm.length_eq]

/-- The `i`th endpoint. -/
def endAt (i : Fin 6) : ℕ :=
  T.endpoints[i.val]'(by rw [T.endpoints_length]; exact i.isLt)

theorem endAt_mono (hp : 0 < p) : Monotone T.endAt := by
  intro i j h
  rcases lt_or_eq_of_le h with ht | rfl
  · exact List.pairwise_iff_getElem.mp (T.endpoints_sorted hp) _ _ _ _ ht
  · exact le_rfl

theorem endAt_zero : T.endAt 0 = 0 := by
  simp [endAt,endpoints]

theorem endAt_last : T.endAt 5 = p := by
  have hl := T.cutOrder_perm.length_eq
  simp [endAt,endpoints,List.getElem_append_right,hl]

theorem length_eq (i : Fin 5) : T.length i = T.endAt i.succ - T.endAt i.castSucc := by
  have hn : i.val < T.endpoints.length := by rw [T.endpoints_length]; omega
  have hm : i.val+1 < T.endpoints.length := by rw [T.endpoints_length]; omega
  unfold length endAt
  change (T.endpoints[i.val+1]?.getD p) - (T.endpoints[i.val]?.getD 0) = _
  rw [List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hn]
  rfl

theorem endAt_atCut (i : Fin 4) :
    T.endAt ⟨i.val+1,by omega⟩ =
      betaFiniteCuts P p (T.cutOrder[i.val]'(by
        rw [T.cutOrder_perm.length_eq]; exact i.isLt)) := by
  have h : i.val < T.cutOrder.length := by
    rw [T.cutOrder_perm.length_eq]
    exact i.isLt
  simp [endAt,endpoints,List.append_assoc,List.getElem_append_left,h]

theorem active_on (hp : 0 < p) {s : ℕ} (i : Fin 5)
    (hl : T.endAt i.castSucc ≤ s) (hh : s < T.endAt i.succ) :
    betaFiniteActiveAt P p s = betaActiveAfter T.cutOrder i := by
  let l := T.cutOrder
  have hlen : l.length = 4 := T.cutOrder_perm.length_eq
  have hm (j : Fin 4) : j ∈ l := by
    rw [T.cutOrder_perm.mem_iff]
    fin_cases j <;> simp
  have he (j : Fin 4) : j ∈ l.take i.val ↔ betaFiniteCuts P p j ≤ s := by
    let a := l.idxOf j
    have ha : a < 4 := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr (hm j)
    have hcut : T.endAt ⟨a+1,by omega⟩ = betaFiniteCuts P p j := by
      rw [T.endAt_atCut ⟨a,ha⟩]
      rw [List.getElem_idxOf]
    rw [List.mem_take_iff_idxOf_lt (hm j), ← hcut]
    change a < i.val ↔ _
    constructor
    · intro h
      exact (T.endAt_mono hp (show (⟨a+1,by omega⟩ : Fin 6) ≤ i.castSucc from by
        change a+1 ≤ i.val; omega)).trans hl
    · intro h
      by_contra! hc
      exact (not_le_of_gt (hh.trans_le (T.endAt_mono hp
        (show i.succ ≤ (⟨a+1,by omega⟩ : Fin 6) from by change i.val+1 ≤ a+1; omega)))) h
  unfold betaFiniteActiveAt betaActiveAfter
  change _ = (if (1 : Fin 4) ∈ l.take i.val then ∅ else {BetaModelRow.a} : Finset BetaModelRow) ∪
    (if (2 : Fin 4) ∈ l.take i.val then ∅ else {BetaModelRow.l₁,BetaModelRow.l₂} : Finset BetaModelRow) ∪
    (if (0 : Fin 4) ∈ l.take i.val then {BetaModelRow.b} else ∅ : Finset BetaModelRow) ∪
      (if (3 : Fin 4) ∈ l.take i.val then {BetaModelRow.h₁,BetaModelRow.h₂} else ∅ : Finset BetaModelRow)
  have h₁ : (1 : Fin 4) ∈ l.take i.val ↔ (P.A 1+1)%p ≤ s := he 1
  have h₂ : (2 : Fin 4) ∈ l.take i.val ↔ P.L 1%p ≤ s := he 2
  have h₀ : (0 : Fin 4) ∈ l.take i.val ↔ P.b 1%p ≤ s := he 0
  have h₃ : (3 : Fin 4) ∈ l.take i.val ↔ P.H 1%p ≤ s := he 3
  simp only [h₁,h₂,h₀,h₃]
  split_ifs <;> simp_all <;> omega

/-- Grouping the actual residues with the same cut data gives the
five integer lengths, also when one or more of the blocks is empty. -/
theorem groupedSum {M : Type*} [AddCommMonoid M] (hp : 0 < p) (f : Finset BetaModelRow → M) :
    (∑ s : Fin p, f (betaFiniteActiveAt P p s.val)) =
      ∑ i : Fin 5, T.length i • f (T.signature.active i) := by
  let g := fun s : ℕ => f (betaFiniteActiveAt P p s)
  let E := T.endAt
  have h (i : Fin 5) :
      (∑ s ∈ Ico (E i.castSucc) (E i.succ), g s) =
        T.length i • f (T.signature.active i) := by
    rw [T.length_eq]
    change (∑ s ∈ Ico (E i.castSucc) (E i.succ),g s) = _
    rw [← Nat.card_Ico, ← Finset.sum_const]
    apply sum_congr rfl
    intro s hs
    rw [mem_Ico] at hs
    exact congrArg f (T.active_on hp i hs.1 hs.2)
  have ht : (∑ i : Fin 5, ∑ s ∈ Ico (E i.castSucc) (E i.succ), g s) =
      ∑ s ∈ Ico (E 0) (E 5), g s := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (∑ s ∈ Ico (E 0) (E 1), g s) +
      ((∑ s ∈ Ico (E 1) (E 2), g s) +
        ((∑ s ∈ Ico (E 2) (E 3), g s) +
          ((∑ s ∈ Ico (E 3) (E 4), g s) +
            (∑ s ∈ Ico (E 4) (E 5), g s)))) = _
    have hE := T.endAt_mono hp
    rw [sum_Ico_consecutive g (hE (show (3 : Fin 6) ≤ 4 by decide)) (hE (show (4 : Fin 6) ≤ 5 by decide)),
      sum_Ico_consecutive g (hE (show (2 : Fin 6) ≤ 3 by decide)) (hE (show (3 : Fin 6) ≤ 5 by decide)),
      sum_Ico_consecutive g (hE (show (1 : Fin 6) ≤ 2 by decide)) (hE (show (2 : Fin 6) ≤ 5 by decide)),
      sum_Ico_consecutive g (hE (show (0 : Fin 6) ≤ 1 by decide)) (hE (show (1 : Fin 6) ≤ 5 by decide))]
  change (∑ s : Fin p, g s.val) = _
  rw [Fin.sum_univ_eq_sum_range g]
  calc
    _ = ∑ i : Fin 5, ∑ s ∈ Ico (E i.castSucc) (E i.succ), g s := by
      simpa only [E,T.endAt_zero,T.endAt_last,Nat.Ico_zero_eq_range] using ht.symm
    _ = _ := sum_congr rfl fun i _ => h i

end BetaOrders

/-- The finite value of an Euler candidate at the type `T`: lengths from the order `π`. -/
def BetaEulerAtom.valueAt (A : BetaEulerAtom) {P : Parameters} {p : ℕ} (T : BetaOrders P p) : ℤ :=
  (p : ℤ) * A.constant + (∑ i, A.lengthWeight i * T.length i) +
    ∑ j, A.boundWeight j * betaFiniteBounds P p j

/-- The R-side finite affine form is the local width sum minus the
four jet budgets, plus the weighted prefix gains. -/
theorem betaRowAtom_valueAt_expand {P : Parameters} {p : ℕ} (T : BetaOrders P p)
    (D : BetaAtomSignature)
    (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ) :
    (betaRowAtom D r capA capL capM).valueAt T =
      -(p : ℤ)*(r : ℤ) +
        (∑ i : Fin 5, (T.length i : ℤ)*((D.dimension-(D.active i).card : ℕ)+(capA i : ℤ))) -
        (∑ j : Fin 4, ((p : ℤ)-(betaFiniteBounds P p j : ℤ))) +
        (∑ j : Fin 3, (((p : ℤ)-(betaFiniteBounds P p ((D.plusOrder[j.val]?.getD 0).castSucc) : ℤ))*
          betaRowPrefixGain capL j)) +
        (((p : ℤ)-(betaFiniteBounds P p 3 : ℤ))*(capM : ℤ)) := by
  let b := fun j : Fin 4 => (betaFiniteBounds P p j : ℤ)
  let μ := fun i : Fin 3 => (D.plusOrder[i.val]?.getD 0).castSucc
  let Δ := betaRowPrefixGain capL
  have hrow :
      (∑ j : Fin 4, (∑ i : Fin 3, if μ i = j then Δ i else 0)*b j) =
      ∑ i : Fin 3, Δ i*b (μ i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    simp [ite_mul]
  have hminus : (∑ j : Fin 4, (if j = 3 then (capM : ℤ) else 0)*b j) =
      (capM : ℤ)*b 3 := by simp [ite_mul]
  have hsum : (∑ j : Fin 4, ((p : ℤ)-b j)) = 4*(p : ℤ)-∑ j : Fin 4, b j := by
    simp [sum_sub_distrib]
  have hw : (∑ j : Fin 3, ((p : ℤ)-b (μ j))*Δ j) =
      (p : ℤ)*(∑ j, Δ j) - ∑ j, Δ j*b (μ j) := by
    simp only [sub_mul,sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _
  unfold BetaEulerAtom.valueAt betaRowAtom
  change (p : ℤ)*(-4-r+(∑ i : Fin 3, Δ i)+(capM : ℤ)) +
    (∑ i : Fin 5, (((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))*(T.length i : ℤ)) +
    (∑ j : Fin 4, (1-(∑ i : Fin 3, if μ i = j then Δ i else 0)-
      (if j=3 then (capM : ℤ) else 0))*b j) =
      -(p : ℤ)*(r : ℤ) +
        (∑ i : Fin 5, (T.length i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))) -
        (∑ j : Fin 4, ((p : ℤ)-b j)) + (∑ j : Fin 3, ((p : ℤ)-b (μ j))*Δ j) +
        (((p : ℤ)-b 3)*(capM : ℤ))
  rw [hsum,hw]
  simp only [sub_mul,one_mul,sum_sub_distrib,hrow,hminus]
  have he (i : Fin 5) :
      (((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))*(T.length i : ℤ) =
      (T.length i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ)) :=
    mul_comm _ _
  simp only [he]
  ring

/-! ### The ordered packets of an arbitrary plus order -/

/-- `σ` indexed by `Fin 3`. -/
def betaLawPlusAt (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) (i : Fin 3) : Fin 3 :=
  σ[i.val]'(by rw [hσ.length_eq]; exact i.isLt)

theorem betaLawPlusAt_injective (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) :
    Function.Injective (betaLawPlusAt σ hσ) := by
  intro i j h
  have nd : σ.Nodup := hσ.nodup_iff.mpr (by decide)
  have hi : i.val < σ.length := by rw [hσ.length_eq]; exact i.isLt
  have hj : j.val < σ.length := by rw [hσ.length_eq]; exact j.isLt
  change σ[i.val] = σ[j.val] at h
  exact Fin.ext (nd.getElem_inj_iff.mp h)

def betaLawPlusExtend (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) (i : Fin 4) : Fin 4 :=
  if h : i.val < 3 then (betaLawPlusAt σ hσ ⟨i.val,h⟩).castSucc else 3

theorem betaLawPlusExtend_injective (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) :
    Function.Injective (betaLawPlusExtend σ hσ) := by
  intro i j h
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
    simp only [betaLawPlusExtend,hi,hj,dif_pos,dif_neg] at h
  · apply Fin.ext
    have hval : (betaLawPlusAt σ hσ ⟨i.val,hi⟩).val = (betaLawPlusAt σ hσ ⟨j.val,hj⟩).val :=
      congrArg (fun t : Fin 4 => t.val) h
    have he : (⟨i.val,hi⟩ : Fin 3) = ⟨j.val,hj⟩ := betaLawPlusAt_injective σ hσ (Fin.ext hval)
    exact congrArg (fun t : Fin 3 => t.val) he
  · have he := congrArg (fun t : Fin 4 => t.val) h
    have hlt := (betaLawPlusAt σ hσ ⟨i.val,hi⟩).isLt
    change (betaLawPlusAt σ hσ ⟨i.val,hi⟩).val = 3 at he
    omega
  · have he := congrArg (fun t : Fin 4 => t.val) h
    have hlt := (betaLawPlusAt σ hσ ⟨j.val,hj⟩).isLt
    change 3 = (betaLawPlusAt σ hσ ⟨j.val,hj⟩).val at he
    omega
  · apply Fin.ext
    have h₁ := i.isLt
    have h₂ := j.isLt
    omega

/-- The residue packets reordered by `σ`, followed by the single minus packet. -/
noncomputable def betaLawOrderedPackets (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (betaLawPlusExtend σ hσ) ⟨betaLawPlusExtend_injective σ hσ,
    Finite.surjective_of_injective (betaLawPlusExtend_injective σ hσ)⟩

theorem betaLawOrderedPackets_plus (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) (i : Fin 3) :
    betaLawOrderedPackets σ hσ i.castSucc = (σ[i.val]?.getD 0).castSucc := by
  have hi : i.val < σ.length := by rw [hσ.length_eq]; exact i.isLt
  change betaLawPlusExtend σ hσ i.castSucc = _
  simp [betaLawPlusExtend,betaLawPlusAt,List.getElem?_eq_getElem hi,i.isLt]

theorem betaLawOrderedPackets_minus (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) :
    betaLawOrderedPackets σ hσ 3 = 3 := by
  change betaLawPlusExtend σ hσ 3 = 3
  simp [betaLawPlusExtend]

theorem betaLawOrderedPackets_node (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) (i : Fin 4) :
    betaLawOrderedPackets σ hσ i = 3 ↔ i = 3 := by
  constructor
  · intro h
    exact (betaLawOrderedPackets σ hσ).injective (h.trans (betaLawOrderedPackets_minus σ hσ).symm)
  · rintro rfl
    exact betaLawOrderedPackets_minus σ hσ

theorem betaLawOrderedPackets_sorted (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) (b : Fin 4 → ℕ)
    (hs : σ.Pairwise (fun i j => b i.castSucc ≤ b j.castSucc)) {i j : Fin 4}
    (hi : i < j) (hj : j.val < 3) :
    b (betaLawOrderedPackets σ hσ i) ≤ b (betaLawOrderedPackets σ hσ j) := by
  have hip : i.val < 3 := lt_trans hi hj
  have hii : i.val < σ.length := by rw [hσ.length_eq]; exact hip
  have hjj : j.val < σ.length := by rw [hσ.length_eq]; exact hj
  have hs' := List.pairwise_iff_getElem.mp hs _ _ hii hjj hi
  have h₁ : betaLawOrderedPackets σ hσ i = (betaLawPlusAt σ hσ ⟨i.val,hip⟩).castSucc := by
    change betaLawPlusExtend σ hσ i = _
    simp [betaLawPlusExtend,hip]
  have h₂ : betaLawOrderedPackets σ hσ j = (betaLawPlusAt σ hσ ⟨j.val,hj⟩).castSucc := by
    change betaLawPlusExtend σ hσ j = _
    simp [betaLawPlusExtend,hj]
  rw [h₁,h₂]
  exact hs'

theorem betaLawPlusOrder_mem_all (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) (j : Fin 3) : j ∈ σ := by
  rw [hσ.mem_iff]
  fin_cases j <;> decide

/-! ### Packet prefixes -/

theorem betaLawPacketPrefix_order (D : BetaAtomSignature) (σ : List (Fin 3))
    (hσ : σ.Perm [0,1,2]) (hb : D.plusOrder = σ) (n : ℕ) (hn : n ≤ 3) :
    ((univ.filter fun i : Fin 4 => i.val < n).image
      (Sum.inr ∘ betaLawOrderedPackets σ hσ) : Finset BetaFunctional) = betaCovectorPrefix D n := by
  let l := σ
  have hlen : l.length = 3 := hσ.length_eq
  have hget (i : Fin 3) :
      betaLawOrderedPackets σ hσ i.castSucc = (l[i.val]'(by rw [hlen]; exact i.isLt)).castSucc := by
    rw [betaLawOrderedPackets_plus]
    change (l[i.val]?.getD 0).castSucc = _
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)]
    rfl
  ext y
  unfold betaCovectorPrefix
  rw [hb, List.mem_toFinset]
  constructor
  · intro hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hlt := (mem_filter.mp hj).2
    let i : Fin 3 := ⟨j.val,hlt.trans_le hn⟩
    have hj : i.castSucc = j := Fin.ext rfl
    let k := l[i.val]'(by rw [hlen]; exact i.isLt)
    have hk : k ∈ l.take n := by
      have ht : i.val < (l.take n).length := by simp [List.length_take,hlen]; omega
      refine List.mem_iff_getElem.mpr ⟨i.val,ht,?_⟩
      rw [List.getElem_take]
    refine List.mem_map.mpr ⟨k,hk,?_⟩
    change Sum.inr k.castSucc = Sum.inr (betaLawOrderedPackets σ hσ j)
    rw [← hj,hget]
  · intro hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hk
    have hlt : j < n := by
      rw [List.length_take] at hj
      exact hj.trans_le (min_le_left _ _)
    let i : Fin 3 := ⟨j,hlt.trans_le hn⟩
    refine mem_image.mpr ⟨i.castSucc,mem_filter.mpr ⟨mem_univ _,hlt⟩,?_⟩
    change Sum.inr (betaLawOrderedPackets σ hσ i.castSucc) = Sum.inr k.castSucc
    rw [hget]
    rw [List.getElem_take] at he
    rw [he]

theorem betaLawPacketPrior_plus (D : BetaAtomSignature) (σ : List (Fin 3))
    (hσ : σ.Perm [0,1,2]) (hb : D.plusOrder = σ) (j : Fin 3) :
    betaPooledPriorLabels (C := BetaModelRow) (betaLawOrderedPackets σ hσ) betaPacketNode j.castSucc =
      betaCovectorPrefix D j.val := by
  unfold betaPooledPriorLabels
  rw [← betaLawPacketPrefix_order D σ hσ hb j.val j.isLt.le]
  congr 1
  ext i
  simp only [mem_filter, mem_univ,true_and]
  constructor
  · exact And.left
  · intro hi
    refine ⟨hi,?_⟩
    have h₁ : i ≠ 3 := by intro h; subst i; have := j.isLt; omega
    have h₂ : j.castSucc ≠ 3 := by
      intro h
      have h' := congrArg (fun t : Fin 4 => t.val) h
      change j.val = 3 at h'
      have := j.isLt
      omega
    simp [betaPacketNode,betaLawOrderedPackets_node,h₁,h₂]

theorem betaLawPacketPrior_minus (σ : List (Fin 3)) (hσ : σ.Perm [0,1,2]) :
    betaPooledPriorLabels (C := BetaModelRow) (betaLawOrderedPackets σ hσ) betaPacketNode 3 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨i,hi,_⟩ := mem_image.mp ha
  obtain ⟨hlt,he⟩ := (mem_filter.mp hi).2
  have hn : i ≠ 3 := hlt.ne
  simp [betaPacketNode,betaLawOrderedPackets_node,hn] at he

theorem betaLawPacketPrior_insert (D : BetaAtomSignature) (σ : List (Fin 3))
    (hσ : σ.Perm [0,1,2]) (hb : D.plusOrder = σ) (j : Fin 3) :
    insert (.inr (betaLawOrderedPackets σ hσ j.castSucc))
      (betaPooledPriorLabels (C := BetaModelRow) (betaLawOrderedPackets σ hσ) betaPacketNode j.castSucc) =
      betaCovectorPrefix D (j.val+1) := by
  rw [betaLawPacketPrior_plus D σ hσ hb, ← betaLawPacketPrefix_order D σ hσ hb j.val j.isLt.le,
    ← betaLawPacketPrefix_order D σ hσ hb (j.val+1) j.isLt]
  change insert ((Sum.inr ∘ betaLawOrderedPackets σ hσ) j.castSucc) _ = _
  rw [← Finset.image_insert]
  congr 1
  ext i
  simp only [Finset.mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|hi)
    · exact Nat.lt_succ_self _
    · exact hi.trans (Nat.lt_succ_self _)
  · intro hi
    by_cases he : i = j.castSucc
    · exact Or.inl he
    · exact Or.inr (by
        have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
        omega)

end CatalanCore.Uniform.Content.Generic.UR
