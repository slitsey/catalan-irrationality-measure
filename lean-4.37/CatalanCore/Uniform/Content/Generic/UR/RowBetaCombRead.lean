module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombKernel
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombDegree
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFullRead
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombCutArithmetic
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPlusOrder

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset Module CatalanMeasure.Parametric

noncomputable section

private abbrev BetaActualCombField (P : Parameters) (p : ℕ) [Fact p.Prime] :=
  BetaJetField (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension)

private def betaActualCombPlus (P : Parameters) (p : ℕ) [Fact p.Prime]
    (ε : Bool) (A : Finset BetaModelRow) :
    Submodule (BetaActualCombField P p) (Fin 3 → BetaActualCombField P p) :=
  betaCombPlusFibre ε (betaCombFibre
    (betaJetGenericPool (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension)) A)

private def betaCombLocalRead (d u : ℕ) (ε : Bool)
    (cap : Finset BetaModelRow → ℕ) (A : Finset BetaModelRow) : ℤ :=
  (d - (A.card+4) : ℕ) + (cap A : ℤ) +
    (if A.card+4 ≤ d ∧ ε = true then 1 else 0) - (u + if ε then 1 else 0 : ℕ)

private theorem betaCombLocalNumber_bound (d a u c v m : ℕ) (ε : Bool)
    (hc : c ≤ v) (hm : (if a+4 ≤ d then 1 else 0) ≤ m) :
    ((d-(a+4) : ℕ) : ℤ) + (c : ℤ) +
      (if a+4 ≤ d ∧ ε = true then 1 else 0) - ((u+if ε then 1 else 0 : ℕ) : ℤ) ≤
    ((d-a : ℕ) : ℤ) - ((min 4 (d-a) : ℕ) : ℤ) -
      (((u+if ε then 1 else 0 : ℕ) : ℤ) - ((v+if ε then m else 0 : ℕ) : ℤ)) := by
  cases ε <;> by_cases h : a+4 ≤ d <;> simp [h] at hm ⊢ <;> omega

/-- GC10's section count for a single constant space. The capacities
are incidences of that space over the generic coefficient pool. -/
private theorem betaCombLocalRead_bound (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1)
    (ε : Bool) (U : Submodule (BetaActualCombField P p) (Fin 3 → BetaActualCombField P p))
    (cap : Finset BetaModelRow → ℕ) (G : ℤ)
    (hcap : ∀ A, cap A ≤ finrank (BetaActualCombField P p)
      (betaActualCombPlus P p ε A ⊓ U : Submodule _ (Fin 3 → _)))
    (hG : G ≤ ∑ j : Fin p, (finrank (BetaActualCombField P p)
      (betaCombDegreeLayer (betaCombSpace ε U) (betaFiniteBounds P p) j) : ℤ)) :
    (∑ i : Fin 5, ((betaFiniteLength P p i : ℤ) *
      betaCombLocalRead (betaFiniteSignature P p).dimension (finrank (BetaActualCombField P p) U)
        ε cap ((betaFiniteSignature P p).active i))) + G ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := betaFiniteSignature P p
  let J := Fin D.dimension
  let K := BetaActualCombField P p
  let M := betaJetGenericPool (ZMod p) BetaModelRow J
  let A := fun s : Fin p => betaFiniteActiveAt P p s.val
  let b := betaFiniteBounds P p
  let V := betaCombSpace ε U
  let F := fun s : Fin p => betaPooledLocalSpace M (A s)
  let W := fun s : Fin p => betaCombFibre M (A s)
  let f := betaCombLocalRead D.dimension (finrank K U) ε cap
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
    simp only [f,betaCombLocalRead]
    change _ ≤ ((finrank K (F s) : ℤ)-finrank K (W s)) -
      ((finrank K (betaCombSpace ε U) : ℤ)-finrank K (betaCombAllow (betaCombSpace ε U) (W s) s))
    rw [hF,hW,hV,he]
    exact betaCombLocalNumber_bound D.dimension (A s).card (finrank K U) (cap (A s)) _ _ ε hc hm
  have hpnt := sum_le_sum (fun s (_ : s ∈ (univ : Finset (Fin p))) => hpoint s)
  have hgroup := betaFiniteGroupedSum P hp.out.pos f
  change (∑ s : Fin p, f (A s)) = _ at hgroup
  rw [hgroup,Finset.sum_sub_distrib] at hpnt
  have hκ : (finrank K (betaPooledJetMatrix M A (fun j => p-b j) w).mulVecLin.ker : ℤ) ≤ (κ : ℤ) := by
    exact_mod_cast hgene
  simp only [nsmul_eq_mul] at hpnt
  let l := ∑ i : Fin 5, (betaFiniteLength P p i : ℤ)*f (D.active i)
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

private theorem betaActualCombPlus_dim (P : Parameters) {p : ℕ} [Fact p.Prime]
    (ε : Bool) (A : Finset BetaModelRow) :
    finrank (BetaActualCombField P p) (betaActualCombPlus P p ε A) =
      betaCombPlusCapacity (betaFiniteSignature P p).dimension ε A := by
  rw [betaCombPlusCapacity_eq]
  change finrank (BetaJetField (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension))
    (betaCombPlusFibre ε (betaCombFibre (betaJetGenericPool (ZMod p) BetaModelRow
      (Fin (betaFiniteSignature P p).dimension)) A)) = _
  have h := betaGenericCombPlus_dim (k := ZMod p) (J := Fin (betaFiniteSignature P p).dimension) A ε
  rw [Fintype.card_fin] at h
  exact h

private theorem betaActualCombPlus_antitone (P : Parameters) {p : ℕ} [Fact p.Prime]
    (ε : Bool) : Antitone (betaActualCombPlus P p ε) :=
  fun _ _ h => betaCombPlusFibre_mono ε
    (betaCombFibre_antitone (betaJetGenericPool (ZMod p) BetaModelRow
      (Fin (betaFiniteSignature P p).dimension)) h)

private def betaCombFullWeights (j : Fin 4) : ℤ := if j.val < 3 then 1 else 0

private theorem betaCombFullWeights_sum (b : Fin 4 → ℕ) :
    (∑ j : Fin 4, betaCombFullWeights j*(b j : ℤ)) =
      ∑ j : Fin 3, (b j.castSucc : ℤ) := by
  rw [Fin.sum_univ_castSucc]
  have h (j : Fin 3) : betaCombFullWeights j.castSucc = 1 := by
    exact if_pos j.isLt
  have hlast : betaCombFullWeights (Fin.last 3) = 0 := rfl
  rw [hlast,zero_mul,add_zero]
  exact sum_congr rfl (fun j _ => by rw [h j,one_mul])

private theorem betaCombSingleWeights_sum (b : Fin 4 → ℕ) (j : Fin 4) :
    (∑ a : Fin 4, (if a=j then (1 : ℤ) else 0)*(b a : ℤ)) = b j := by
  simp [ite_mul]

private theorem betaCombAtom_bound (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1)
    (ε : Bool) (U : Submodule (BetaActualCombField P p) (Fin 3 → BetaActualCombField P p))
    (cap : Finset BetaModelRow → ℕ) (w : Fin 4 → ℤ)
    (hcap : ∀ A, cap A ≤ finrank (BetaActualCombField P p)
      (betaActualCombPlus P p ε A ⊓ U : Submodule _ (Fin 3 → _)))
    (hG : (∑ j : Fin 4, w j*(betaFiniteBounds P p j : ℤ)) +
      (if ε then (betaFiniteBounds P p 3 : ℤ) else 0) ≤
        ∑ j : Fin p, (finrank (BetaActualCombField P p)
          (betaCombDegreeLayer (betaCombSpace ε U) (betaFiniteBounds P p) j) : ℤ)) :
    let D := betaFiniteSignature P p
    (betaCombAtom D (if ε then 1 else 0) (finrank (BetaActualCombField P p) U)
      (fun i => cap (D.active i)) w).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let D := betaFiniteSignature P p
  let K := BetaActualCombField P p
  let b := betaFiniteBounds P p
  have h := betaCombLocalRead_bound P hn hg ε U cap _ hcap hG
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
        (fun a : ℤ => (∑ j : Fin 4, w j*(b j : ℤ))+a) (betaCombSingleWeights_sum b 3)
  change (betaCombAtom D (if ε then 1 else 0) (finrank K U) (fun i => cap (D.active i)) w).finiteValue P p ≤ _
  unfold BetaEulerAtom.finiteValue
  simp only [betaCombAtom,betaCombPointwise,mul_zero,zero_add]
  change (∑ i : Fin 5, _ * (betaFiniteLength P p i : ℤ)) + (∑ j, _ * (b j : ℤ)) ≤ _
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
    betaCombLocalRead D.dimension (finrank K U) ε cap (D.active i)
  unfold betaCombLocalRead
  rw [he]
  have hc : ((if (D.active i).card+4 ≤ D.dimension ∧ ε = true then 1 else 0 : ℕ) : ℤ) =
      (if (D.active i).card+4 ≤ D.dimension ∧ ε = true then 1 else 0 : ℤ) := by
    split <;> simp
  rw [hc]

private theorem betaCombFull_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (ε : Bool) :
    let D := betaFiniteSignature P p
    (betaCombAtom D (if ε then 1 else 0) 3
      (fun i => betaCombPlusCapacity D.dimension ε (D.active i)) betaCombFullWeights).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let K := BetaActualCombField P p
  let U : Submodule K (Fin 3 → K) := ⊤
  let b := betaFiniteBounds P p
  have hcap (A : Finset BetaModelRow) :
      betaCombPlusCapacity (betaFiniteSignature P p).dimension ε A ≤
        finrank K (betaActualCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) := by
    rw [show (betaActualCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) = _ from
      inf_eq_left.mpr (show betaActualCombPlus P p ε A ≤ U from le_top),
      betaActualCombPlus_dim]
  have hG := betaCombDegree_full_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos) ε
  rw [← betaCombFullWeights_sum] at hG
  have h := betaCombAtom_bound P hn hg ε U _ betaCombFullWeights hcap hG.ge
  have hU : finrank (BetaActualCombField P p) U = 3 := by
    rw [show U = ⊤ from rfl,finrank_top,Module.finrank_pi,Fintype.card_fin]
  rw [hU] at h
  exact h

private theorem betaCombMinus_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) :
    (betaCombAtom (betaFiniteSignature P p) 1 0 (fun _ => 0) (fun _ => 0)).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let K := BetaActualCombField P p
  let U : Submodule K (Fin 3 → K) := ⊥
  let b := betaFiniteBounds P p
  have hG := betaCombDegree_minus_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos 3)
  have h := betaCombAtom_bound P hn hg true U (fun _ => 0) (fun _ => 0)
    (fun _ => Nat.zero_le _) (by
      simp only [zero_mul,Finset.sum_const_zero,↓reduceIte,zero_add]
      change (b 3 : ℤ) ≤ ∑ d : Fin p, (finrank K
        (betaCombDegreeLayer (betaCombSpace true (⊥ : Submodule K (Fin 3 → K))) b d) : ℤ)
      exact hG.ge)
  have hU : finrank (BetaActualCombField P p) U = 0 := finrank_bot _ _
  rw [hU] at h
  exact h

private theorem betaCombLine_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (ε : Bool)
    (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hj : ∀ k ∈ J, betaFiniteBounds P p j.castSucc ≤ betaFiniteBounds P p k.castSucc)
    (hI : let d := (betaFiniteSignature P p).dimension
      betaCombPositiveCoordinate d ε X.card < betaCombPositiveCoordinate d ε (J.card+X.card)) :
    let D := betaFiniteSignature P p
    (betaCombAtom D (if ε then 1 else 0) 1
      (fun i => if X ⊆ betaModelRows \ D.active i ∨
        betaCombPlusCapacity D.dimension ε (D.active i) = 3 then 1 else 0)
      (fun a => if a=j.castSucc then 1 else 0)).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := betaFiniteSignature P p
  let K := BetaActualCombField P p
  let b := betaFiniteBounds P p
  let C := betaModelRows \ X
  let s := betaCombPlusCapacity D.dimension ε
  let cap := fun A => if X ⊆ betaModelRows \ A ∨ s A = 3 then 1 else 0
  have h := betaCombLine_positive D.dimension ε X J hI
  have h' : let r := Fintype.card (Fin D.dimension)-(C.card+if ε then 0 else 1)
      min (3-J.card) r < min 3 r := by simpa only [C,Fintype.card_fin] using h
  obtain ⟨U,hU,hW,hJ⟩ := betaGenericCombLine_exists (k := ZMod p) (J := Fin D.dimension) C J ε h'
  change U ≤ betaActualCombPlus P p ε C at hW
  have hc (A : Finset BetaModelRow) :
      cap A ≤ finrank K (betaActualCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) := by
    unfold cap
    split_ifs with he
    · have hu : U ≤ betaActualCombPlus P p ε A := by
        rcases he with hx | hd
        · have hsub : A ⊆ C := by
            intro a ha
            refine mem_sdiff.mpr ⟨betaModelRows_mem a,?_⟩
            intro he
            exact (mem_sdiff.mp (hx he)).2 ha
          exact hW.trans (betaActualCombPlus_antitone P ε hsub)
        · have htop : betaActualCombPlus P p ε A = ⊤ := by
            apply Submodule.eq_top_iff_finrank_eq.mpr
            rw [betaActualCombPlus_dim,Module.finrank_pi,Fintype.card_fin]
            exact hd
          rw [htop]
          exact le_top
      rw [inf_eq_right.mpr hu,hU]
    · exact Nat.zero_le _
  have hd := betaCombDegree_line_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos) ε J
    (b j.castSucc) (betaFiniteBounds_le P hp.out.pos j.castSucc) hj U hU hJ
  rw [← betaCombSingleWeights_sum b j.castSucc] at hd
  have he := betaCombAtom_bound P hn hg ε U cap (fun a => if a=j.castSucc then 1 else 0) hc hd
  have hU' : finrank (BetaActualCombField P p) U = 1 := hU
  rw [hU'] at he
  exact he

private theorem betaCombPlane_atom (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (ε : Bool)
    (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3)
    (hj : ∀ k ∈ J, betaFiniteBounds P p k.castSucc ≤ betaFiniteBounds P p j.castSucc)
    (hI : let d := (betaFiniteSignature P p).dimension
      betaCombNegativeCoordinate d ε X.card < betaCombNegativeCoordinate d ε (J.card+X.card)) :
    let D := betaFiniteSignature P p
    let s := betaCombPlusCapacity D.dimension ε
    (betaCombAtom D (if ε then 1 else 0) 2
      (fun i => if X ⊆ D.active i ∨ s (D.active i) = 0 then s (D.active i)
        else s (D.active i)-1)
      (fun a => betaCombFullWeights a-(if a=j.castSucc then 1 else 0))).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := betaFiniteSignature P p
  let K := BetaActualCombField P p
  let b := betaFiniteBounds P p
  let s := betaCombPlusCapacity D.dimension ε
  let cap := fun A => if X ⊆ A ∨ s A = 0 then s A else s A-1
  have h := betaCombPlane_positive D.dimension ε X J hI
  have h' : Fintype.card (Fin D.dimension)-(X.card+if ε then 0 else 1) < J.card := by
    simpa only [Fintype.card_fin] using h
  obtain ⟨y,_,hX,hU⟩ := betaGenericCombPlane_exists (k := ZMod p) (J := Fin D.dimension) X J ε h'
  let U := (y.comp (betaCoordinateRestriction J)).ker
  change betaActualCombPlus P p ε X ≤ U at hX
  have hc (A : Finset BetaModelRow) :
      cap A ≤ finrank K (betaActualCombPlus P p ε A ⊓ U : Submodule K (Fin 3 → K)) := by
    have hA : finrank K (betaActualCombPlus P p ε A) = s A := betaActualCombPlus_dim P ε A
    unfold cap
    split_ifs with he
    · rcases he with he | hz
      · have hl := (betaActualCombPlus_antitone P ε he).trans hX
        rw [inf_eq_left.mpr hl,hA]
      · rw [hz]
        exact Nat.zero_le _
    · rw [← hA]
      exact betaCombPlane_inter (y.comp (betaCoordinateRestriction J)) _
  have hd := betaCombDegree_plane_sum (K := K) (p := p) b (betaFiniteBounds_le P hp.out.pos) ε J
    (b j.castSucc) (betaFiniteBounds_le P hp.out.pos j.castSucc) hj y
  have hweights :
      (∑ a : Fin 4, (betaCombFullWeights a-(if a=j.castSucc then 1 else 0))*(b a : ℤ)) =
        (∑ a : Fin 3, (b a.castSucc : ℤ)) - b j.castSucc := by
    rw [show (∑ a : Fin 4, (betaCombFullWeights a-(if a=j.castSucc then 1 else 0))*(b a : ℤ)) =
      (∑ a : Fin 4, betaCombFullWeights a*(b a : ℤ)) -
        (∑ a : Fin 4, (if a=j.castSucc then (1 : ℤ) else 0)*(b a : ℤ)) by
          simp only [sub_mul,Finset.sum_sub_distrib]]
    rw [betaCombFullWeights_sum,betaCombSingleWeights_sum]
  rw [← hweights] at hd
  have he := betaCombAtom_bound P hn hg ε U cap
    (fun a => betaCombFullWeights a-(if a=j.castSucc then 1 else 0)) hc hd
  have hU' : finrank (BetaActualCombField P p) U = 2 := hU
  rw [hU'] at he
  exact he

private theorem betaCombSubsets_nonempty (J : Finset (Fin 3))
    (h : J ∈ ([0,1,2] : List (Fin 3)).sublists.filterMap fun l =>
      if l.isEmpty then none else some l.toFinset) : J.Nonempty := by
  obtain ⟨l,_,hl⟩ := List.mem_filterMap.mp h
  cases l with
  | nil => simp at hl
  | cons a l =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,Option.some.injEq] at hl
      subst J
      exact ⟨a,by simp⟩

/-- Every finite GC10 atom is certified by the corresponding
constant subspace, followed by generic-to-actual specialization. -/
theorem betaActualPool_combAtoms_of_order (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1)
    (horder : (betaFiniteSignature P p).plusOrder.Pairwise (fun i j =>
      betaFiniteBounds P p i.castSucc ≤ betaFiniteBounds P p j.castSucc))
    (hmem : ∀ j : Fin 3, j ∈ (betaFiniteSignature P p).plusOrder)
    (a : BetaEulerAtom) (ha : a ∈ betaCombAtoms (betaFiniteSignature P p)) :
    a.finiteValue P p ≤ (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := betaFiniteSignature P p
  let b := fun j : Fin 3 => betaFiniteBounds P p j.castSucc
  change a ∈ betaCombAtoms D at ha
  unfold betaCombAtoms at ha
  obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp ha
  have he' : e = 0 ∨ e = 1 := by simpa using he
  obtain ⟨ε,rfl⟩ : ∃ ε : Bool, (if ε then 1 else 0 : ℕ) = e := by
    rcases he' with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain rfl | ha := List.mem_cons.mp ha
  · cases ε
    · exact betaCombFull_atom P hn hg false
    · exact betaCombFull_atom P hn hg true
  obtain hm | ho := List.mem_append.mp ha
  · cases ε
    · simp at hm
    · simp only [↓reduceIte,List.mem_singleton] at hm
      subst a
      exact betaCombMinus_atom P hn hg
  obtain ⟨J,hJ,ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨X,_,ho⟩ := List.mem_flatMap.mp ho
  have hJ₀ := betaCombSubsets_nonempty J hJ
  let lo := (D.plusOrder.find? (· ∈ J)).getD 0
  let hi := (D.plusOrder.reverse.find? (· ∈ J)).getD 0
  have hlo : ∀ j ∈ J, b lo ≤ b j :=
    (betaFindFirst_le b J D.plusOrder 0 horder hJ₀ (fun j _ => hmem j)).2
  have hr : D.plusOrder.reverse.Pairwise (fun i j => b j ≤ b i) :=
    List.pairwise_reverse.mpr horder
  have hhi : ∀ j ∈ J, b j ≤ b hi := by
    have hm : ∀ j ∈ J, j ∈ D.plusOrder.reverse := fun j _ => List.mem_reverse.mpr (hmem j)
    exact (betaFindFirst_le (α := ℕᵒᵈ) b J D.plusOrder.reverse 0 hr hJ₀ hm).2
  have hcast : ((if ε then 1 else 0 : ℕ) : ℤ) = (if ε then 1 else 0 : ℤ) := by
    cases ε <;> rfl
  simp only [hcast] at ho
  let s := betaCombPlusCapacity D.dimension ε
  rcases List.mem_append.mp ho with hl | hp'
  · change a ∈ (if betaCombPositiveCoordinate D.dimension ε X.card <
        betaCombPositiveCoordinate D.dimension ε (J.card+X.card) then
      [betaCombAtom D (if ε then 1 else 0) 1
        (fun i => if X ⊆ betaModelRows \ D.active i ∨ s (D.active i) = 3 then 1 else 0)
        (fun j => if j = lo.castSucc then 1 else 0)] else []) at hl
    by_cases h : betaCombPositiveCoordinate D.dimension ε X.card <
      betaCombPositiveCoordinate D.dimension ε (J.card+X.card)
    · rw [if_pos h,List.mem_singleton] at hl
      subst a
      exact betaCombLine_atom P hn hg ε X J lo hlo h
    · rw [if_neg h] at hl
      exact (List.not_mem_nil hl).elim
  · change a ∈ (if betaCombNegativeCoordinate D.dimension ε X.card <
        betaCombNegativeCoordinate D.dimension ε (J.card+X.card) then
      [betaCombAtom D (if ε then 1 else 0) 2
        (fun i => if X ⊆ D.active i ∨ s (D.active i) = 0 then s (D.active i) else s (D.active i)-1)
        (fun j => betaCombFullWeights j - if j = hi.castSucc then 1 else 0)] else []) at hp'
    by_cases h : betaCombNegativeCoordinate D.dimension ε X.card <
      betaCombNegativeCoordinate D.dimension ε (J.card+X.card)
    · rw [if_pos h,List.mem_singleton] at hp'
      subst a
      exact betaCombPlane_atom P hn hg ε X J hi hhi h
    · rw [if_neg h] at hp'
      exact (List.not_mem_nil hp').elim

end

end CatalanCore.Uniform.Content.Generic.UR
