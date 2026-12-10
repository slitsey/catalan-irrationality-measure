module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFullRead
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPacketPrefixes
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowBounds
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowFormula

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module CatalanMeasure.Parametric

noncomputable section

abbrev BetaFiniteJetField (P : Parameters) (p : ℕ) [Fact p.Prime] :=
  BetaJetField (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension)

abbrev BetaFiniteJetDual (P : Parameters) (p : ℕ) [Fact p.Prime] :=
  Module.Dual (BetaFiniteJetField P p) (Fin (betaFiniteSignature P p).dimension → BetaFiniteJetField P p)

def betaFiniteJetSpan (P : Parameters) (p : ℕ) [Fact p.Prime] (A : Finset BetaFunctional) :
    Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p) :=
  betaPooledDualSpan (betaJetGenericPool (ZMod p) BetaModelRow (Fin (betaFiniteSignature P p).dimension)) A

theorem betaFiniteJetSpan_finrank (P : Parameters) (p : ℕ) [Fact p.Prime] (A : Finset BetaFunctional) :
    finrank (BetaFiniteJetField P p) (betaFiniteJetSpan P p A) = betaUniformRank (betaFiniteSignature P p) A := by
  unfold betaFiniteJetSpan betaUniformRank
  rw [betaJetGenericDualSpan_finrank, Fintype.card_fin]

theorem betaFiniteJetSpan_meet (P : Parameters) (p : ℕ) [Fact p.Prime] (A B : Finset BetaFunctional) :
    finrank (BetaFiniteJetField P p) (betaFiniteJetSpan P p A ⊓ betaFiniteJetSpan P p B :
      Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p)) = betaFlatMeet (betaFiniteSignature P p) A B := by
  unfold betaFiniteJetSpan betaFlatMeet betaUniformRank
  rw [betaJetGenericDualSpan_meet, Fintype.card_fin]

/-- Any constant dual subspace with the given incidence capacities
certifies the corresponding finite GC4 Euler value. -/
theorem betaActualPool_rowCertificate (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) (hd : 4 ≤ (betaFiniteSignature P p).dimension)
    (Θ : Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p))
    (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ)
    (hΘ : finrank (BetaFiniteJetField P p) Θ = r)
    (hA : ∀ i, capA i ≤ finrank (BetaFiniteJetField P p)
      (Θ ⊓ betaFiniteJetSpan P p (betaRowLabels ((betaFiniteSignature P p).active i)) :
        Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p)))
    (hL : ∀ j : Fin 3, capL j ≤ finrank (BetaFiniteJetField P p)
      (Θ ⊓ betaFiniteJetSpan P p (betaCovectorPrefix (betaFiniteSignature P p) (j.val+1)) :
        Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p)))
    (hM : capM ≤ finrank (BetaFiniteJetField P p)
      (Θ ⊓ betaFiniteJetSpan P p {betaMinusLabel} :
        Submodule (BetaFiniteJetField P p) (BetaFiniteJetDual P p))) :
    (betaRowAtom (betaFiniteSignature P p) r capA capL capM).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := betaFiniteSignature P p
  let K := BetaFiniteJetField P p
  let V := BetaFiniteJetDual P p
  let T := betaFiniteJetSpan P p
  let A := fun s : Fin p => betaFiniteActiveAt P p s.val
  let b := fun j => (betaFiniteBounds P p j : ℚ)
  let e := betaOrderedPackets b
  let m := betaActualJetOrder P p
  let w := fun (n : Bool) (t : ℕ) (s : Fin p) => (if n then (-1 : ZMod p)^s.val else 1)*(s.val : ZMod p)^t
  have hb : D.plusOrder = betaPlusOrder b := rfl
  have hm (i : Fin 4) : (m i : ℤ) = (p : ℤ)-betaFiniteBounds P p i :=
    Int.ofNat_sub (betaFiniteBounds_le P hp.out.pos i)
  have he (j : Fin 3) : e j.castSucc = (D.plusOrder[j.val]?.getD 0).castSucc :=
    betaOrderedPackets_plus b j
  have horder (i j : Fin 4) (hij : i.val < j.val) (hs : betaPacketNode (e i) = betaPacketNode (e j)) :
      m (e j) ≤ m (e i) := by
    have hj : j.val < 3 := by
      by_contra! h
      have h₁ : j = 3 := Fin.ext (by have := j.isLt; omega)
      have h₂ : i ≠ 3 := by intro h₂; subst i j; omega
      simp [betaPacketNode,e,betaOrderedPackets_node,h₁,h₂] at hs
    have ho := betaOrderedPackets_sorted b (show i < j from hij) hj
    change (betaFiniteBounds P p (e i) : ℚ) ≤ (betaFiniteBounds P p (e j) : ℚ) at ho
    exact Nat.sub_le_sub_left (by exact_mod_cast ho) _
  obtain ⟨R,hR⟩ := betaActualPool_reduce P p hn hg
  have h := betaGenericRowBound A m betaPacketNode w e Θ (by simpa using hd) horder R
  have hw : (fun a : Σ j, Fin (m j) => w (betaPacketNode a.1) a.2.val) = betaActualJetWeight P p := by
    funext a s
    simp [w,betaPacketNode,betaActualJetWeight]
  rw [hw] at h
  have hR' : (finrank (ZMod p) (betaPooledJetMatrix R A m (betaActualJetWeight P p)).mulVecLin.ker : ℤ) ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by exact_mod_cast hR
  have hbound := h.trans hR'
  let c := fun j : Fin 3 => finrank K (Θ ⊓ T (betaCovectorPrefix D (j.val+1)) : Submodule K V)
  let z := finrank K (Θ ⊓ T {betaMinusLabel} : Submodule K V)
  let σ := fun X : Finset BetaModelRow => (D.dimension : ℤ)-finrank K (T (betaRowLabels X) ⊔ Θ : Submodule K V)
  have hlocal (i : Fin 5) : (D.dimension-(D.active i).card : ℕ)+(capA i : ℤ)-(r : ℤ) ≤ σ (D.active i) := by
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (T (betaRowLabels (D.active i))) Θ
    rw [hΘ, betaFiniteJetSpan_finrank, inf_comm] at hr
    have hbase : (betaRowLabels (D.active i)).card = (D.active i).card :=
      card_image_of_injective _ Sum.inl_injective
    unfold betaUniformRank at hr
    rw [hbase] at hr
    have hh := hA i
    change capA i ≤ finrank K (Θ ⊓ T (betaRowLabels (D.active i)) : Submodule K V) at hh
    change finrank K (T (betaRowLabels (D.active i)) ⊔ Θ : Submodule K V) +
      finrank K (Θ ⊓ T (betaRowLabels (D.active i)) : Submodule K V) =
        min (D.active i).card D.dimension+r at hr
    dsimp [σ]
    omega
  have hgroup := betaFiniteGroupedSum P hp.out.pos σ
  have hplen := betaFiniteGroupedSum P hp.out.pos (fun _ => (1 : ℤ))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hplen
  have hwidth : -(p : ℤ)*(r : ℤ) +
      (∑ i : Fin 5, (betaFiniteLength P p i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))) ≤
      ∑ s : Fin p, σ (A s) := by
    rw [hgroup]
    simp only [nsmul_eq_mul]
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 5))) =>
      mul_le_mul_of_nonneg_left (hlocal i) (Nat.cast_nonneg (betaFiniteLength P p i) : (0 : ℤ) ≤ _))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,← hplen] at hs
    linarith
  have hgain :
      (∑ j : Fin 4, (m (e j) : ℤ) *
        ((finrank K (Θ ⊓ T (insert (.inr (e j)) (betaPooledPriorLabels e betaPacketNode j)) : Submodule K V) : ℤ) -
          finrank K (Θ ⊓ T (betaPooledPriorLabels e betaPacketNode j) : Submodule K V))) =
      (∑ j : Fin 3, (m (e j.castSucc) : ℤ)*betaRowPrefixGain c j) + (m 3 : ℤ)*z := by
    rw [Fin.sum_univ_castSucc]
    have hbot : T ∅ = ⊥ := by simp [T,betaFiniteJetSpan,betaPooledDualSpan]
    have hprefix (j : Fin 3) : finrank K (Θ ⊓ T (betaCovectorPrefix D j.val) : Submodule K V) =
        if j.val = 0 then 0 else c (Fin.ofNat 3 (j.val-1)) := by
      fin_cases j
      · have hz : betaCovectorPrefix D 0 = ∅ := by simp [betaCovectorPrefix]
        change finrank K (Θ ⊓ T (betaCovectorPrefix D 0) : Submodule K V) = 0
        rw [hz,hbot,inf_bot_eq,finrank_bot]
      · rfl
      · rfl
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro j _
      rw [betaPacketPrior_insert D b hb j,betaPacketPrior_plus D b hb j,hprefix j]
      rfl
    · change (m (e 3) : ℤ) *
        ((finrank K (Θ ⊓ T (insert (.inr (e 3)) (betaPooledPriorLabels e betaPacketNode 3)) : Submodule K V) : ℤ) -
          finrank K (Θ ⊓ T (betaPooledPriorLabels e betaPacketNode 3) : Submodule K V)) = (m 3 : ℤ)*z
      have hz : e 3 = 3 := betaOrderedPackets_minus b
      rw [hz,betaPacketPrior_minus b,hbot,inf_bot_eq,finrank_bot,Nat.cast_zero,sub_zero,insert_empty_eq]
      rfl
  have hsav :
      (∑ j : Fin 3, (m (e j.castSucc) : ℤ)*betaRowPrefixGain capL j) + (m 3 : ℤ)*capM ≤
      (∑ j : Fin 3, (m (e j.castSucc) : ℤ)*betaRowPrefixGain c j) + (m 3 : ℤ)*z := by
    apply add_le_add
    · apply betaRowPrefix_savings_mono
      · exact_mod_cast horder 0 1 (by decide) (by simp [betaPacketNode,e,betaOrderedPackets_node])
      · exact_mod_cast horder 1 2 (by decide) (by simp [betaPacketNode,e,betaOrderedPackets_node])
      · positivity
      · exact hL
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM) (Nat.cast_nonneg _)
  rw [betaRowAtom_finite_expand]
  simp only [← hm]
  change -(p : ℤ)*(r : ℤ) +
    (∑ i : Fin 5, (betaFiniteLength P p i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))) -
    (∑ j : Fin 4, (m j : ℤ)) +
    (∑ j : Fin 3, (m ((D.plusOrder[j.val]?.getD 0).castSucc) : ℤ)*betaRowPrefixGain capL j) +
      (m 3 : ℤ)*(capM : ℤ) ≤ _
  simp only [← he]
  simp only [Fintype.card_fin] at hbound
  change (∑ s : Fin p, σ (A s)) - (∑ j : Fin 4, (m (e j) : ℤ)) +
    (∑ j : Fin 4, (m (e j) : ℤ) *
      ((finrank K (Θ ⊓ T (insert (.inr (e j)) (betaPooledPriorLabels e betaPacketNode j)) : Submodule K V) : ℤ) -
        finrank K (Θ ⊓ T (betaPooledPriorLabels e betaPacketNode j) : Submodule K V))) ≤ _ at hbound
  rw [hgain,Equiv.sum_comp e (fun j => (m j : ℤ))] at hbound
  linarith only [hwidth,hsav,hbound]

end

end CatalanCore.Uniform.Content.Generic.UR
