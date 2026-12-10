module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLawOrder
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowRead

/-! # Beta law, row atoms (CB01)

The full, F2 and F1 row atoms bound the corank of the actual jet system, for every type
`T = (π, σ)`.  These are the statements of `RowBetaFullRead` (full atom), `RowBetaRowRead`
(`betaActualPool_rowCertificate`) and `RowBetaRowIncidence` (F2, F1), with the signature
`betaFiniteSignature P p` (two `mergeSort`s) replaced by `T.signature`, and the finite value
`finiteValue` by `valueAt T`.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module CatalanMeasure.Parametric

noncomputable section

/-- The full R-side atom of GC4 is a finite lower bound within the
actual reduced coefficient pool. -/
theorem betaLawFullAtom (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) :
    (betaRowAtom T.signature 0 (fun _ => 0) (fun _ => 0) 0).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := T.signature
  let m := betaActualJetOrder P p
  let A := fun s : Fin p => betaFiniteActiveAt P p s.val
  obtain ⟨R,hR⟩ := betaActualPool_reduce P p hn hg
  have h := (betaPooledFullAtom R A m (betaActualJetWeight P p)).trans hR
  simp only [Fintype.card_fin] at h
  let κ := finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker
  have hs : (∑ s : Fin p, (D.dimension-(A s).card)) ≤ κ+∑ j, m j := by
    change (∑ s : Fin p, (D.dimension-(A s).card))-(∑ j, m j) ≤ κ at h
    omega
  have hz : (∑ s : Fin p, ((D.dimension-(A s).card : ℕ) : ℤ)) -
      (∑ j, (m j : ℤ)) ≤ (κ : ℤ) := by
    have h' : ((∑ s : Fin p, (D.dimension-(A s).card) : ℕ) : ℤ) ≤
        (κ : ℤ)+((∑ j, m j : ℕ) : ℤ) := by exact_mod_cast hs
    push_cast at h'
    linarith
  have hgroup := T.groupedSum hp.out.pos (fun X => ((D.dimension-X.card : ℕ) : ℤ))
  change (∑ s : Fin p, ((D.dimension-(A s).card : ℕ) : ℤ)) = _ at hgroup
  rw [hgroup] at hz
  have hm : (∑ j, (m j : ℤ)) = ∑ j : Fin 4, ((p : ℤ)-betaFiniteBounds P p j) :=
    sum_congr rfl fun j _ => Int.ofNat_sub (betaFiniteBounds_le P hp.out.pos j)
  rw [hm] at hz
  rw [betaRowAtom_valueAt_expand]
  simpa [D,betaRowPrefixGain,nsmul_eq_mul] using hz

/-- Any constant dual subspace with the given incidence capacities
certifies the corresponding finite GC4 Euler value. -/
theorem betaLawRowCertificate (P : Parameters) {p : ℕ} [hp : Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (hd : 4 ≤ T.signature.dimension)
    (Θ : Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p))
    (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ)
    (hΘ : finrank (BetaFiniteJetField P p) Θ = r)
    (hA : ∀ i, capA i ≤ finrank (BetaFiniteJetField P p)
      (Θ ⊓ betaFiniteJetSpan P p (betaRowLabels (T.signature.active i)) :
        Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p)))
    (hL : ∀ j : Fin 3, capL j ≤ finrank (BetaFiniteJetField P p)
      (Θ ⊓ betaFiniteJetSpan P p (betaCovectorPrefix T.signature (j.val+1)) :
        Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p)))
    (hM : capM ≤ finrank (BetaFiniteJetField P p)
      (Θ ⊓ betaFiniteJetSpan P p {betaMinusLabel} :
        Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p))) :
    (betaRowAtom T.signature r capA capL capM).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := T.signature
  let K := BetaFiniteJetField P p
  let V := BetaFiniteJetDual P p
  let TS := betaFiniteJetSpan P p
  let A := fun s : Fin p => betaFiniteActiveAt P p s.val
  let e := betaLawOrderedPackets T.plusOrder T.plusOrder_perm
  let m := betaActualJetOrder P p
  let w := fun (n : Bool) (t : ℕ) (s : Fin p) => (if n then (-1 : ZMod p)^s.val else 1)*(s.val : ZMod p)^t
  have hb : D.plusOrder = T.plusOrder := rfl
  have hm (i : Fin 4) : (m i : ℤ) = (p : ℤ)-betaFiniteBounds P p i :=
    Int.ofNat_sub (betaFiniteBounds_le P hp.out.pos i)
  have he (j : Fin 3) : e j.castSucc = (D.plusOrder[j.val]?.getD 0).castSucc :=
    betaLawOrderedPackets_plus T.plusOrder T.plusOrder_perm j
  have horder (i j : Fin 4) (hij : i.val < j.val) (hs : betaPacketNode (e i) = betaPacketNode (e j)) :
      m (e j) ≤ m (e i) := by
    have hj : j.val < 3 := by
      by_contra! h
      have h₁ : j = 3 := Fin.ext (by have := j.isLt; omega)
      have h₂ : i ≠ 3 := by intro h₂; subst i j; omega
      simp [betaPacketNode,e,betaLawOrderedPackets_node,h₁,h₂] at hs
    have ho := betaLawOrderedPackets_sorted T.plusOrder T.plusOrder_perm (betaFiniteBounds P p)
      T.plusOrder_sorted (show i < j from hij) hj
    exact Nat.sub_le_sub_left ho _
  obtain ⟨R,hR⟩ := betaActualPool_reduce P p hn hg
  have h := betaGenericRowBound A m betaPacketNode w e Θ
    (by have hd' : 4 ≤ (betaFiniteSignature P p).dimension := hd
        simpa using hd') horder R
  have hw : (fun a : Σ j, Fin (m j) => w (betaPacketNode a.1) a.2.val) = betaActualJetWeight P p := by
    funext a s
    simp [w,betaPacketNode,betaActualJetWeight]
  rw [hw] at h
  have hR' : (finrank (ZMod p) (betaPooledJetMatrix R A m (betaActualJetWeight P p)).mulVecLin.ker : ℤ) ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by exact_mod_cast hR
  have hbound := h.trans hR'
  let c := fun j : Fin 3 => finrank K (Θ ⊓ TS (betaCovectorPrefix D (j.val+1)) : Submodule K V)
  let z := finrank K (Θ ⊓ TS {betaMinusLabel} : Submodule K V)
  let σ := fun X : Finset BetaModelRow =>
    (D.dimension : ℤ)-finrank K (TS (betaRowLabels X) ⊔ Θ : Submodule K V)
  have hlocal (i : Fin 5) : (D.dimension-(D.active i).card : ℕ)+(capA i : ℤ)-(r : ℤ) ≤ σ (D.active i) := by
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (TS (betaRowLabels (D.active i))) Θ
    rw [hΘ, betaFiniteJetSpan_finrank, inf_comm] at hr
    have hbase : (betaRowLabels (D.active i)).card = (D.active i).card :=
      card_image_of_injective _ Sum.inl_injective
    unfold betaUniformRank at hr
    rw [hbase] at hr
    have hh := hA i
    change capA i ≤ finrank K (Θ ⊓ TS (betaRowLabels (D.active i)) : Submodule K V) at hh
    change finrank K (TS (betaRowLabels (D.active i)) ⊔ Θ : Submodule K V) +
      finrank K (Θ ⊓ TS (betaRowLabels (D.active i)) : Submodule K V) =
        min (D.active i).card D.dimension+r at hr
    dsimp [σ]
    omega
  have hgroup := T.groupedSum hp.out.pos σ
  have hplen := T.groupedSum hp.out.pos (fun _ => (1 : ℤ))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hplen
  have hwidth : -(p : ℤ)*(r : ℤ) +
      (∑ i : Fin 5, (T.length i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))) ≤
      ∑ s : Fin p, σ (A s) := by
    rw [hgroup]
    simp only [nsmul_eq_mul]
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 5))) =>
      mul_le_mul_of_nonneg_left (hlocal i) (Nat.cast_nonneg (T.length i) : (0 : ℤ) ≤ _))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,← hplen] at hs
    linarith
  have hgain :
      (∑ j : Fin 4, (m (e j) : ℤ) *
        ((finrank K (Θ ⊓ TS (insert (.inr (e j)) (betaPooledPriorLabels e betaPacketNode j)) : Submodule K V) : ℤ) -
          finrank K (Θ ⊓ TS (betaPooledPriorLabels e betaPacketNode j) : Submodule K V))) =
      (∑ j : Fin 3, (m (e j.castSucc) : ℤ)*betaRowPrefixGain c j) + (m 3 : ℤ)*z := by
    rw [Fin.sum_univ_castSucc]
    have hbot : TS ∅ = ⊥ := by simp [TS,betaFiniteJetSpan,betaPooledDualSpan]
    have hprefix (j : Fin 3) : finrank K (Θ ⊓ TS (betaCovectorPrefix D j.val) : Submodule K V) =
        if j.val = 0 then 0 else c (Fin.ofNat 3 (j.val-1)) := by
      fin_cases j
      · have hz : betaCovectorPrefix D 0 = ∅ := by simp [betaCovectorPrefix]
        change finrank K (Θ ⊓ TS (betaCovectorPrefix D 0) : Submodule K V) = 0
        rw [hz,hbot,inf_bot_eq,finrank_bot]
      · rfl
      · rfl
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro j _
      rw [betaLawPacketPrior_insert D T.plusOrder T.plusOrder_perm hb j,
        betaLawPacketPrior_plus D T.plusOrder T.plusOrder_perm hb j,hprefix j]
      rfl
    · change (m (e 3) : ℤ) *
        ((finrank K (Θ ⊓ TS (insert (.inr (e 3)) (betaPooledPriorLabels e betaPacketNode 3)) : Submodule K V) : ℤ) -
          finrank K (Θ ⊓ TS (betaPooledPriorLabels e betaPacketNode 3) : Submodule K V)) = (m 3 : ℤ)*z
      have hz : e 3 = 3 := betaLawOrderedPackets_minus T.plusOrder T.plusOrder_perm
      rw [hz,betaLawPacketPrior_minus T.plusOrder T.plusOrder_perm,hbot,inf_bot_eq,finrank_bot,
        Nat.cast_zero,sub_zero,insert_empty_eq]
      rfl
  have hsav :
      (∑ j : Fin 3, (m (e j.castSucc) : ℤ)*betaRowPrefixGain capL j) + (m 3 : ℤ)*capM ≤
      (∑ j : Fin 3, (m (e j.castSucc) : ℤ)*betaRowPrefixGain c j) + (m 3 : ℤ)*z := by
    apply add_le_add
    · apply betaRowPrefix_savings_mono
      · exact_mod_cast horder 0 1 (by decide) (by simp [betaPacketNode,e,betaLawOrderedPackets_node])
      · exact_mod_cast horder 1 2 (by decide) (by simp [betaPacketNode,e,betaLawOrderedPackets_node])
      · positivity
      · exact hL
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM) (Nat.cast_nonneg _)
  rw [betaRowAtom_valueAt_expand]
  simp only [← hm]
  change -(p : ℤ)*(r : ℤ) +
    (∑ i : Fin 5, (T.length i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))) -
    (∑ j : Fin 4, (m j : ℤ)) +
    (∑ j : Fin 3, (m ((D.plusOrder[j.val]?.getD 0).castSucc) : ℤ)*betaRowPrefixGain capL j) +
      (m 3 : ℤ)*(capM : ℤ) ≤ _
  simp only [← he]
  simp only [Fintype.card_fin] at hbound
  change (∑ s : Fin p, σ (A s)) - (∑ j : Fin 4, (m (e j) : ℤ)) +
    (∑ j : Fin 4, (m (e j) : ℤ) *
      ((finrank K (Θ ⊓ TS (insert (.inr (e j)) (betaPooledPriorLabels e betaPacketNode j)) : Submodule K V) : ℤ) -
        finrank K (Θ ⊓ TS (betaPooledPriorLabels e betaPacketNode j) : Submodule K V))) ≤ _ at hbound
  rw [hgain,Equiv.sum_comp e (fun j => (m j : ℤ))] at hbound
  linarith only [hwidth,hsav,hbound]

private theorem betaLawSubspace_choose {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (T : Submodule K V) {r : ℕ} (hr : r ≤ finrank K T) :
    ∃ Θ : Submodule K V, Θ ≤ T ∧ finrank K Θ = r := by
  let b := Module.finBasis K T
  let e := Fin.castLEEmb hr
  let v := fun i : Fin r => T.subtype (b (e i))
  let Θ := Submodule.span K (Set.range v)
  have hi : LinearIndependent K v :=
    (b.linearIndependent.comp e e.injective).map' T.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Θ, Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (b (e i)).property
  · rw [finrank_span_eq_card hi,Fintype.card_fin]

private theorem betaLawJetSpan_mono (P : Parameters) (p : ℕ) [Fact p.Prime]
    {A B : Finset BetaFunctional} (h : A ⊆ B) :
    betaFiniteJetSpan P p A ≤ betaFiniteJetSpan P p B :=
  Submodule.span_mono (Set.image_mono h)

/-- F2 uses the exact two-flat intersections of the joint row and
covector span. -/
theorem betaLawF2 (P : Parameters) {p : ℕ} [Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (hd : 4 ≤ T.signature.dimension)
    (U : Finset BetaFunctional) :
    let D := T.signature
    (betaRowAtom D (betaUniformRank D U) (fun i => betaFlatMeet D U (betaRowLabels (D.active i)))
      (fun j => betaFlatMeet D U (betaCovectorPrefix D (j.val+1)))
      (betaFlatMeet D U {betaMinusLabel})).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  let Θ := betaFiniteJetSpan P p U
  exact betaLawRowCertificate P T hn hg hd Θ _ _ _ _
    (betaFiniteJetSpan_finrank P p U)
    (fun _ => (betaFiniteJetSpan_meet P p U _).ge)
    (fun _ => (betaFiniteJetSpan_meet P p U _).ge)
    ((betaFiniteJetSpan_meet P p U _).ge)

/-- F1 needs only a subspace of the prescribed dimension in the
intersection of the two flats. The lower incidences are forced by
dimension, so a generic choice of that subspace is unnecessary. -/
theorem betaLawF1 (P : Parameters) {p : ℕ} [Fact p.Prime] (T : BetaOrders P p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (hd : 4 ≤ T.signature.dimension)
    (X Y : Finset BetaFunctional) (r : ℕ)
    (hr : r ≤ betaFlatMeet T.signature X Y) :
    let D := T.signature
    let s := betaFlatMeet D X Y
    let capA := fun i => min s (betaFlatMeet D X (betaRowLabels (D.active i)) + betaUniformRank D Y - D.dimension)
    let capL := fun j : Fin 3 => betaFlatMeet D X (Y ∩ betaCovectorPrefix D (j.val+1))
    let capM := if betaMinusLabel ∈ Y then betaFlatMeet D X {betaMinusLabel} else 0
    let forced := fun cap : ℕ => r+cap-s
    (betaRowAtom D r (forced ∘ capA) (forced ∘ capL) (forced capM)).valueAt T ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := T.signature
  let K := BetaFiniteJetField P p
  let V := BetaFiniteJetDual P p
  let TS := betaFiniteJetSpan P p
  let Z : Submodule K V := TS X ⊓ TS Y
  let s := betaFlatMeet D X Y
  have hZ : finrank K Z = s := betaFiniteJetSpan_meet P p X Y
  have hrd : r ≤ finrank K Z := hZ.symm ▸ hr
  obtain ⟨Θ,hΘ,hΘdim⟩ := betaLawSubspace_choose Z hrd
  have hf (R : Submodule K V) (cap : ℕ) (hcap : cap ≤ finrank K (Z ⊓ R : Submodule K V)) :
      r + cap - s ≤ finrank K (Θ ⊓ R : Submodule K V) := by
    have h := betaIntersection_lower hΘ (inf_le_left : (Z ⊓ R : Submodule K V) ≤ Z)
    rw [hΘdim,hZ,← inf_assoc,inf_eq_left.mpr hΘ] at h
    omega
  refine betaLawRowCertificate P T hn hg hd Θ r _ _ _ hΘdim ?_ ?_ ?_
  · intro i
    apply hf
    let A := betaRowLabels (D.active i)
    let W : Submodule K V := TS X ⊓ TS A
    have hW : finrank K W = betaFlatMeet D X A := betaFiniteJetSpan_meet P p X A
    have hV : finrank K V = D.dimension := by
      rw [show finrank K V = Fintype.card (Fin (betaFiniteSignature P p).dimension) from
        Module.finrank_eq_card_basis ((Pi.basisFun K (Fin (betaFiniteSignature P p).dimension)).dualBasis)]
      exact Fintype.card_fin _
    have h := betaIntersection_lower (le_top : W ≤ (⊤ : Submodule K V)) (show TS Y ≤ ⊤ from le_top)
    rw [finrank_top,hV,hW,betaFiniteJetSpan_finrank] at h
    have he : W ⊓ TS Y = Z ⊓ TS A := by
      dsimp [W,Z]
      ac_rfl
    rw [he] at h
    exact (min_le_right _ _).trans h
  · intro j
    apply hf
    let A := betaCovectorPrefix D (j.val+1)
    have h₁ : TS (Y ∩ A) ≤ TS Y := betaLawJetSpan_mono P p inter_subset_left
    have h₂ : TS (Y ∩ A) ≤ TS A := betaLawJetSpan_mono P p inter_subset_right
    have h : (TS X ⊓ TS (Y ∩ A) : Submodule K V) ≤ Z ⊓ TS A :=
      le_inf (le_inf inf_le_left (inf_le_right.trans h₁)) (inf_le_right.trans h₂)
    exact (betaFiniteJetSpan_meet P p X (Y ∩ A)).ge.trans (Submodule.finrank_mono h)
  · by_cases hy : betaMinusLabel ∈ Y
    · simp only [if_pos hy]
      apply hf
      have hY : TS {betaMinusLabel} ≤ TS Y := betaLawJetSpan_mono P p (singleton_subset_iff.mpr hy)
      have he : (TS X ⊓ TS {betaMinusLabel} : Submodule K V) ≤ Z ⊓ TS {betaMinusLabel} :=
        le_inf (le_inf inf_le_left (inf_le_right.trans hY)) inf_le_right
      exact (betaFiniteJetSpan_meet P p X {betaMinusLabel}).ge.trans (Submodule.finrank_mono he)
    · simp only [if_neg hy,add_zero,Nat.sub_eq_zero_of_le hr,zero_le]

end

end CatalanCore.Uniform.Content.Generic.UR
