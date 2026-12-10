module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLawOrder
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombRead

/-! # Beta law, combined (comb) atoms (CB01)

The full, minus, line and plane atoms of `RowBetaCombRead` (lines 17-358), with the signature
`betaFiniteSignature P p` replaced by `T.signature` and `finiteValue` by `valueAt T`.  The
generator dispatch (`betaActualPool_combAtoms_of_order`, lines 371-441) is not copied.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset Module CatalanMeasure.Parametric

noncomputable section

private abbrev BetaLawCombField (P : Parameters) (p : ℕ) [Fact p.Prime] :=
  BetaJetField (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension)

private def betaLawCombPlus (P : Parameters) (p : ℕ) [Fact p.Prime]
    (ε : Bool) (A : Finset BetaModelRow) :
    Submodule (BetaLawCombField P p) (Fin 3 → BetaLawCombField P p) :=
  betaCombPlusFibre ε (betaCombFibre
    (betaJetGenericPool (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension)) A)

private def betaLawCombLocalRead (d u : ℕ) (ε : Bool)
    (cap : Finset BetaModelRow → ℕ) (A : Finset BetaModelRow) : ℤ :=
  (d - (A.card+4) : ℕ) + (cap A : ℤ) +
    (if A.card+4 ≤ d ∧ ε = true then 1 else 0) - (u + if ε then 1 else 0 : ℕ)

private theorem betaLawCombLocalNumber_bound (d a u c v m : ℕ) (ε : Bool)
    (hc : c ≤ v) (hm : (if a+4 ≤ d then 1 else 0) ≤ m) :
    ((d-(a+4) : ℕ) : ℤ) + (c : ℤ) +
      (if a+4 ≤ d ∧ ε = true then 1 else 0) - ((u+if ε then 1 else 0 : ℕ) : ℤ) ≤
    ((d-a : ℕ) : ℤ) - ((min 4 (d-a) : ℕ) : ℤ) -
      (((u+if ε then 1 else 0 : ℕ) : ℤ) - ((v+if ε then m else 0 : ℕ) : ℤ)) := by
  cases ε <;> by_cases h : a+4 ≤ d <;> simp [h] at hm ⊢ <;> omega

/-- GC10's section count for a single constant space. The capacities
are incidences of that space over the generic coefficient pool. -/
private theorem betaLawCombLocalRead_bound (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1)
    (ε : Bool) (U : Submodule (BetaLawCombField P p) (Fin 3 → BetaLawCombField P p))
    (cap : Finset BetaModelRow → ℕ) (G : ℤ)
    (hcap : ∀ A, cap A ≤ finrank (BetaLawCombField P p)
      (betaLawCombPlus P p ε A ⊓ U : Submodule _ (Fin 3 → _)))
    (hG : G ≤ ∑ j : Fin p, (finrank (BetaLawCombField P p)
      (betaCombDegreeLayer (betaCombSpace ε U) (betaFiniteBounds P p) j) : ℤ)) :
    (∑ i : Fin 5, ((T.length i : ℤ) *
      betaLawCombLocalRead T.signature.dimension (finrank (BetaLawCombField P p) U)
        ε cap (T.signature.active i))) + G ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := T.signature
  let J := Fin (betaFiniteSignature P p).dimension
  let K := BetaLawCombField P p
  let M := betaJetGenericPool (ZMod p) BetaModelRow J
  let A := fun s : Fin p => betaFiniteActiveAt P p s.val
  let b := betaFiniteBounds P p
  let V := betaCombSpace ε U
  let F := fun s : Fin p => betaPooledLocalSpace M (A s)
  let W := fun s : Fin p => betaCombFibre M (A s)
  let f := betaLawCombLocalRead D.dimension (finrank K U) ε cap
  let w : (Σ j, Fin (betaActualJetOrder P p j)) → Fin p → K := betaCombJetWeight (p := p) K b
  let w₀ : (Σ j, Fin (betaActualJetOrder P p j)) → Fin p → K :=
    fun a s => algebraMap (ZMod p) K (betaActualJetWeight P p a s)
  let κ := finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker
  obtain ⟨R,hR⟩ := betaActualPool_reduce P p hn hg
  have hw : w₀ = w := by
    funext a s
    simp only [w₀,w,betaCombJetWeight,betaCombSignScalar,betaCombResidue,betaActualJetWeight,
      map_mul,map_pow,map_neg,map_one]
    split <;> simp
  have hs := betaJetGeneric_kernel_le R A (betaActualJetOrder P p) (betaActualJetWeight P p)
  change finrank K (betaPooledJetMatrix M A (betaActualJetOrder P p) w₀).mulVecLin.ker ≤ _ at hs
  rw [hw] at hs
  have hgene := hs.trans hR
  have hL := betaCombPooled_bound M A b (betaFiniteBounds_le P hp.out.pos) V
  dsimp only at hL
  have hJ : Fintype.card J = D.dimension := Fintype.card_fin _
  have hpoint (s : Fin p) : f (A s) ≤
      ((finrank K (F s) : ℤ)-finrank K (W s)) -
        ((finrank K V : ℤ)-finrank K (betaCombAllow V (W s) s)) := by
    have hF : finrank K (F s) = D.dimension-(A s).card :=
      (betaGenericCombLocal_dim (k := ZMod p) (J := J) (A s)).trans
        (congrArg (· - (A s).card) hJ)
    have hW : finrank K (W s) = min 4 (D.dimension-(A s).card) :=
      (betaGenericCombFibre_dim (k := ZMod p) (J := J) (A s)).trans
        (congrArg (fun d => min 4 (d - (A s).card)) hJ)
    have hV := betaCombSpace_dim ε U
    have he := betaCombAllow_space_dim s ε (W s) U
    rw [betaCombSpace_inter_dim] at he
    have hc := hcap (A s)
    have hm := betaGenericCombFibre_minus_le (k := ZMod p) (J := J) (A s)
    change (if (A s).card+4 ≤ Fintype.card J then 1 else 0) ≤
      finrank K (W s ⊓ betaPlusProjection.ker : Submodule K (Fin 4 → K)) at hm
    rw [hJ] at hm
    change cap (A s) ≤ finrank K (betaCombPlusFibre ε (W s) ⊓ U :
      Submodule K (Fin 3 → K)) at hc
    change _ = finrank K (betaCombPlusFibre ε (W s) ⊓ U : Submodule K (Fin 3 → K)) + _ at he
    change _ = _ at hV
    simp only [f,betaLawCombLocalRead]
    change _ ≤ ((finrank K (F s) : ℤ)-finrank K (W s)) -
      ((finrank K (betaCombSpace ε U) : ℤ)-finrank K (betaCombAllow (betaCombSpace ε U) (W s) s))
    rw [hF,hW,hV,he]
    exact betaLawCombLocalNumber_bound D.dimension (A s).card (finrank K U) (cap (A s)) _ _ ε hc hm
  have hpnt := sum_le_sum (fun s (_ : s ∈ (univ : Finset (Fin p))) => hpoint s)
  have hgroup := T.groupedSum hp.out.pos f
  change (∑ s : Fin p, f (A s)) = _ at hgroup
  rw [hgroup,Finset.sum_sub_distrib] at hpnt
  have hκ : (finrank K (betaPooledJetMatrix M A (fun j => p-b j) w).mulVecLin.ker : ℤ) ≤ (κ : ℤ) := by
    exact_mod_cast hgene
  simp only [nsmul_eq_mul] at hpnt
  let l := ∑ i : Fin 5, (T.length i : ℤ)*f (D.active i)
  let c := ∑ s : Fin p, ((finrank K (F s) : ℤ)-finrank K (W s))
  let g := ∑ j : Fin p, (finrank K (betaCombDegreeLayer V b j) : ℤ)
  let d := ∑ s : Fin p, ((finrank K V : ℤ)-finrank K (betaCombAllow V (W s) s))
  let k : ℤ := finrank K (betaPooledJetMatrix M A (fun j => p-b j) w).mulVecLin.ker
  change l ≤ c-d at hpnt
  change G ≤ g at hG
  change c+g-d ≤ k at hL
  change k ≤ (κ : ℤ) at hκ
  change l + G ≤ (κ : ℤ)
  linarith only [hpnt,hG,hL,hκ]

private theorem betaLawCombPlus_dim (P : Parameters) {p : ℕ} [Fact p.Prime]
    (ε : Bool) (A : Finset BetaModelRow) :
    finrank (BetaLawCombField P p) (betaLawCombPlus P p ε A) =
      betaCombPlusCapacity (betaFiniteSignature P p).dimension ε A := by
  rw [betaCombPlusCapacity_eq]
  change finrank (BetaJetField (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension))
    (betaCombPlusFibre ε (betaCombFibre (betaJetGenericPool (ZMod p) BetaModelRow
      (Fin (betaFiniteSignature P p).dimension)) A)) = _
  have h := betaGenericCombPlus_dim (k := ZMod p) (J := Fin (betaFiniteSignature P p).dimension) A ε
  rw [Fintype.card_fin] at h
  exact h

private theorem betaLawCombPlus_antitone (P : Parameters) {p : ℕ} [Fact p.Prime]
    (ε : Bool) : Antitone (betaLawCombPlus P p ε) :=
  fun _ _ h => betaCombPlusFibre_mono ε
    (betaCombFibre_antitone (betaJetGenericPool (ZMod p) BetaModelRow
      (Fin (betaFiniteSignature P p).dimension)) h)

def betaLawCombFullWeights (j : Fin 4) : ℤ := if j.val < 3 then 1 else 0

private theorem betaLawCombFullWeights_sum (b : Fin 4 → ℕ) :
    (∑ j : Fin 4, betaLawCombFullWeights j*(b j : ℤ)) =
      ∑ j : Fin 3, (b j.castSucc : ℤ) := by
  rw [Fin.sum_univ_castSucc]
  have h (j : Fin 3) : betaLawCombFullWeights j.castSucc = 1 := by
    exact if_pos j.isLt
  have hlast : betaLawCombFullWeights (Fin.last 3) = 0 := rfl
  rw [hlast,zero_mul,add_zero]
  exact sum_congr rfl (fun j _ => by rw [h j,one_mul])

private theorem betaLawCombSingleWeights_sum (b : Fin 4 → ℕ) (j : Fin 4) :
    (∑ a : Fin 4, (if a=j then (1 : ℤ) else 0)*(b a : ℤ)) = b j := by
  simp [ite_mul]

private theorem betaLawCombAtom_bound (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1)
    (ε : Bool) (U : Submodule (BetaLawCombField P p) (Fin 3 → BetaLawCombField P p))
    (cap : Finset BetaModelRow → ℕ) (w : Fin 4 → ℤ)
    (hcap : ∀ A, cap A ≤ finrank (BetaLawCombField P p)
      (betaLawCombPlus P p ε A ⊓ U : Submodule _ (Fin 3 → _)))
    (hG : (∑ j : Fin 4, w j*(betaFiniteBounds P p j : ℤ)) +
      (if ε then (betaFiniteBounds P p 3 : ℤ) else 0) ≤
        ∑ j : Fin p, (finrank (BetaLawCombField P p)
          (betaCombDegreeLayer (betaCombSpace ε U) (betaFiniteBounds P p) j) : ℤ)) :
    let D := T.signature
    (betaCombAtom D (if ε then 1 else 0) (finrank (BetaLawCombField P p) U)
      (fun i => cap (D.active i)) w).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let D := T.signature
  let K := BetaLawCombField P p
  let b := betaFiniteBounds P p
  have h := betaLawCombLocalRead_bound P T hn hg ε U cap _ hcap hG
  have hε (A : Finset BetaModelRow) :
      (if A.card+4 ≤ D.dimension then (if ε then 1 else 0 : ℕ) else 0 : ℕ) =
        if A.card+4 ≤ D.dimension ∧ ε = true then 1 else 0 := by
    cases ε <;> by_cases he : A.card+4 ≤ D.dimension <;> simp [he]
  have hw :
      (∑ j : Fin 4, (w j + (if j=3 then ((if ε then 1 else 0 : ℕ) : ℤ) else 0))*(b j : ℤ)) =
        (∑ j : Fin 4, w j*(b j : ℤ)) + (if ε then (b 3 : ℤ) else 0) := by
    simp only [add_mul,Finset.sum_add_distrib]
    cases ε
    · simp
    · simpa only [↓reduceIte,Nat.cast_one] using congrArg
        (fun a : ℤ => (∑ j : Fin 4, w j*(b j : ℤ))+a) (betaLawCombSingleWeights_sum b 3)
  change (betaCombAtom D (if ε then 1 else 0) (finrank K U) (fun i => cap (D.active i)) w).valueAt T ≤ _
  unfold BetaEulerAtom.valueAt
  simp only [betaCombAtom,betaCombPointwise,mul_zero,zero_add]
  change (∑ i : Fin 5, _ * (T.length i : ℤ)) + (∑ j, _ * (b j : ℤ)) ≤ _
  rw [hw]
  refine le_trans ?_ h
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := hε (D.active i)
  change ((D.dimension-((D.active i).card+4) : ℕ) : ℤ) + (cap (D.active i) : ℤ) +
    ((if (D.active i).card+4 ≤ D.dimension then (if ε then 1 else 0) else 0 : ℕ) : ℤ) -
    ((finrank K U+(if ε then 1 else 0) : ℕ) : ℤ) ≤
    betaLawCombLocalRead D.dimension (finrank K U) ε cap (D.active i)
  unfold betaLawCombLocalRead
  rw [he]
  have hc : ((if (D.active i).card+4 ≤ D.dimension ∧ ε = true then 1 else 0 : ℕ) : ℤ) =
      (if (D.active i).card+4 ≤ D.dimension ∧ ε = true then 1 else 0 : ℤ) := by
    split <;> simp
  rw [hc]

theorem betaLawCombFull_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (ε : Bool) :
    let D := T.signature
    (betaCombAtom D (if ε then 1 else 0) 3
      (fun i => betaCombPlusCapacity D.dimension ε (D.active i)) betaLawCombFullWeights).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let K := BetaLawCombField P p
  let U : Submodule K (Fin 3 → K) := ⊤
  let b := betaFiniteBounds P p
  have hcap (A : Finset BetaModelRow) :
      betaCombPlusCapacity (betaFiniteSignature P p).dimension ε A ≤
        finrank K (betaLawCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) := by
    rw [show (betaLawCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) = _ from
      inf_eq_left.mpr (show betaLawCombPlus P p ε A ≤ U from le_top),
      betaLawCombPlus_dim]
  have hG := betaCombDegree_full_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos) ε
  rw [← betaLawCombFullWeights_sum] at hG
  have h := betaLawCombAtom_bound P T hn hg ε U _ betaLawCombFullWeights hcap hG.ge
  have hU : finrank (BetaLawCombField P p) U = 3 := by
    rw [show U = ⊤ from rfl,finrank_top,Module.finrank_pi,Fintype.card_fin]
  rw [hU] at h
  exact h

theorem betaLawCombMinus_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) :
    (betaCombAtom T.signature 1 0 (fun _ => 0) (fun _ => 0)).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let K := BetaLawCombField P p
  let U : Submodule K (Fin 3 → K) := ⊥
  let b := betaFiniteBounds P p
  have hG := betaCombDegree_minus_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos 3)
  have h := betaLawCombAtom_bound P T hn hg true U (fun _ => 0) (fun _ => 0)
    (fun _ => Nat.zero_le _) (by
      simp only [zero_mul,Finset.sum_const_zero,↓reduceIte,zero_add]
      change (b 3 : ℤ) ≤ ∑ d : Fin p, (finrank K
        (betaCombDegreeLayer (betaCombSpace true (⊥ : Submodule K (Fin 3 → K))) b d) : ℤ)
      exact hG.ge)
  have hU : finrank (BetaLawCombField P p) U = 0 := finrank_bot _ _
  rw [hU] at h
  exact h

theorem betaLawCombLine_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (ε : Bool)
    (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hj : ∀ k ∈ J, betaFiniteBounds P p j.castSucc ≤ betaFiniteBounds P p k.castSucc)
    (hI : let d := T.signature.dimension
      betaCombPositiveCoordinate d ε X.card < betaCombPositiveCoordinate d ε (J.card+X.card)) :
    let D := T.signature
    (betaCombAtom D (if ε then 1 else 0) 1
      (fun i => if X ⊆ betaModelRows \ D.active i ∨
        betaCombPlusCapacity D.dimension ε (D.active i) = 3 then 1 else 0)
      (fun a => if a=j.castSucc then 1 else 0)).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := T.signature
  let K := BetaLawCombField P p
  let b := betaFiniteBounds P p
  let C := betaModelRows \ X
  let s := betaCombPlusCapacity D.dimension ε
  let cap := fun A => if X ⊆ betaModelRows \ A ∨ s A = 3 then 1 else 0
  have h := betaCombLine_positive D.dimension ε X J hI
  have h' : let r := Fintype.card (Fin (betaFiniteSignature P p).dimension)-(C.card+if ε then 0 else 1)
      min (3-J.card) r < min 3 r := by
    simp only [C,Fintype.card_fin]
    exact h
  obtain ⟨U,hU,hW,hJ⟩ := betaGenericCombLine_exists (k := ZMod p)
    (J := Fin (betaFiniteSignature P p).dimension) C J ε h'
  change U ≤ betaLawCombPlus P p ε C at hW
  have hc (A : Finset BetaModelRow) :
      cap A ≤ finrank K (betaLawCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) := by
    unfold cap
    split_ifs with he
    · have hu : U ≤ betaLawCombPlus P p ε A := by
        rcases he with hx | hd
        · have hsub : A ⊆ C := by
            intro a ha
            refine mem_sdiff.mpr ⟨betaModelRows_mem a,?_⟩
            intro he
            exact (mem_sdiff.mp (hx he)).2 ha
          exact hW.trans (betaLawCombPlus_antitone P ε hsub)
        · have htop : betaLawCombPlus P p ε A = ⊤ := by
            apply Submodule.eq_top_iff_finrank_eq.mpr
            rw [betaLawCombPlus_dim,Module.finrank_pi,Fintype.card_fin]
            exact hd
          rw [htop]
          exact le_top
      rw [inf_eq_right.mpr hu,hU]
    · exact Nat.zero_le _
  have hd := betaCombDegree_line_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos) ε J
    (b j.castSucc) (betaFiniteBounds_le P hp.out.pos j.castSucc) hj U hU hJ
  rw [← betaLawCombSingleWeights_sum b j.castSucc] at hd
  have he := betaLawCombAtom_bound P T hn hg ε U cap (fun a => if a=j.castSucc then 1 else 0) hc hd
  have hU' : finrank (BetaLawCombField P p) U = 1 := hU
  rw [hU'] at he
  exact he

theorem betaLawCombPlane_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (ε : Bool)
    (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hj : ∀ k ∈ J, betaFiniteBounds P p k.castSucc ≤ betaFiniteBounds P p j.castSucc)
    (hI : let d := T.signature.dimension
      betaCombNegativeCoordinate d ε X.card < betaCombNegativeCoordinate d ε (J.card+X.card)) :
    let D := T.signature
    let s := betaCombPlusCapacity D.dimension ε
    (betaCombAtom D (if ε then 1 else 0) 2
      (fun i => if X ⊆ D.active i ∨ s (D.active i) = 0 then s (D.active i)
        else s (D.active i)-1)
      (fun a => betaLawCombFullWeights a-(if a=j.castSucc then 1 else 0))).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := T.signature
  let K := BetaLawCombField P p
  let b := betaFiniteBounds P p
  let s := betaCombPlusCapacity D.dimension ε
  let cap := fun A => if X ⊆ A ∨ s A = 0 then s A else s A-1
  have h := betaCombPlane_positive D.dimension ε X J hI
  have h' : Fintype.card (Fin (betaFiniteSignature P p).dimension)-(X.card+if ε then 0 else 1) < J.card := by
    simp only [Fintype.card_fin]
    exact h
  obtain ⟨y,_,hX,hU⟩ := betaGenericCombPlane_exists (k := ZMod p)
    (J := Fin (betaFiniteSignature P p).dimension) X J ε h'
  let U := (y.comp (betaCoordinateRestriction J)).ker
  change betaLawCombPlus P p ε X ≤ U at hX
  have hc (A : Finset BetaModelRow) :
      cap A ≤ finrank K (betaLawCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) := by
    have hA : finrank K (betaLawCombPlus P p ε A) = s A := betaLawCombPlus_dim P ε A
    unfold cap
    split_ifs with he
    · rcases he with he | hz
      · have hl := (betaLawCombPlus_antitone P ε he).trans hX
        rw [inf_eq_left.mpr hl,hA]
      · rw [hz]
        exact Nat.zero_le _
    · rw [← hA]
      exact betaCombPlane_inter (y.comp (betaCoordinateRestriction J)) _
  have hd := betaCombDegree_plane_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos) ε J
    (b j.castSucc) (betaFiniteBounds_le P hp.out.pos j.castSucc) hj y
  have hweights :
      (∑ a : Fin 4, (betaLawCombFullWeights a-(if a=j.castSucc then 1 else 0))*(b a : ℤ)) =
        (∑ a : Fin 3, (b a.castSucc : ℤ)) - b j.castSucc := by
    rw [show (∑ a : Fin 4, (betaLawCombFullWeights a-(if a=j.castSucc then 1 else 0))*(b a : ℤ)) =
      (∑ a : Fin 4, betaLawCombFullWeights a*(b a : ℤ)) -
        (∑ a : Fin 4, (if a=j.castSucc then (1 : ℤ) else 0)*(b a : ℤ)) by
          simp only [sub_mul,Finset.sum_sub_distrib]]
    rw [betaLawCombFullWeights_sum,betaLawCombSingleWeights_sum]
  rw [← hweights] at hd
  have he := betaLawCombAtom_bound P T hn hg ε U cap
    (fun a => betaLawCombFullWeights a-(if a=j.castSucc then 1 else 0)) hc hd
  have hU' : finrank (BetaLawCombField P p) U = 2 := hU
  rw [hU'] at he
  exact he

end

end CatalanCore.Uniform.Content.Generic.UR
