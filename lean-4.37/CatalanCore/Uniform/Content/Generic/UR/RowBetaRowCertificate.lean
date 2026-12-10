module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOrderedJets

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {k I C J : Type*} [Field k] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq C] [DecidableEq J]

def betaPooledPriorLabels (e : Fin 4 ≃ Fin 4) (node : Fin 4 → Bool) (j : Fin 4) :
    Finset (C ⊕ Fin 4) :=
  (univ.filter fun i : Fin 4 => i < j ∧ node (e i) = node (e j)).image (Sum.inr ∘ e)

theorem betaPooledPrior_span (P : Matrix (C ⊕ Fin 4) J k)
    (e : Fin 4 ≃ Fin 4) (node : Fin 4 → Bool) (j : Fin 4) :
    betaPriorCovectors (betaPooledCovector P ∘ e) (node ∘ e) j =
      betaPooledDualSpan P (betaPooledPriorLabels e node j) := by
  classical
  unfold betaPriorCovectors betaPooledDualSpan
  congr 1
  ext L
  constructor
  · rintro ⟨i,hi,hn,rfl⟩
    refine ⟨.inr (e i), mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi,hn⟩,rfl⟩,?_⟩
    exact (betaPooledCovector_dual P (e i)).symm
  · rintro ⟨a,ha,rfl⟩
    have ha' : a ∈ betaPooledPriorLabels (C := C) e node j := ha
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha'
    have htest := (mem_filter.mp hi).2
    exact ⟨i,htest.1,htest.2,by rw [← he]; exact betaPooledCovector_dual P (e i)⟩

private theorem betaPooledPrior_omit (e : Fin 4 ≃ Fin 4) (node : Fin 4 → Bool) (j : Fin 4) :
    Sum.inr (e j) ∉ betaPooledPriorLabels (C := C) e node j := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hq : i = j := e.injective (Sum.inr.inj he)
  exact (lt_irrefl j) (hq ▸ (mem_filter.mp hi).2.1)

theorem betaGenericPrior_new (e : Fin 4 ≃ Fin 4) (node : Fin 4 → Bool)
    (j : Fin 4) (hd : 4 ≤ Fintype.card J) :
    betaPooledCovector (betaJetGenericPool k C J) (e j) ∉
      betaPriorCovectors (betaPooledCovector (betaJetGenericPool k C J) ∘ e) (node ∘ e) j := by
  let A := betaPooledPriorLabels (C := C) e node j
  let P := betaJetGenericPool k C J
  have ha : A.card < 4 := by
    have hf := Finset.card_image_le (s := univ.filter fun i : Fin 4 => i < j ∧ node (e i) = node (e j))
      (f := ((Sum.inr ∘ e) : Fin 4 → C ⊕ Fin 4))
    let S := univ.filter fun i : Fin 4 => i < j ∧ node (e i) = node (e j)
    have hS : S ⊂ univ := (Finset.ssubset_iff_of_subset (subset_univ S)).mpr
      ⟨j,mem_univ _,by simp [S]⟩
    have hb : S.card < 4 := by
      simpa only [card_univ,Fintype.card_fin] using (card_lt_card hS)
    exact hf.trans_lt hb
  rw [betaPooledPrior_span]
  change betaPooledCovector P (e j) ∉ betaPooledDualSpan P A
  intro he
  have hins : betaPooledDualSpan P (insert (.inr (e j)) A) = betaPooledDualSpan P A := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      rcases mem_insert.mp hi with rfl | hi
      · change dotProductEquiv (BetaJetField k C J) J (P.row (.inr (e j))) ∈ betaPooledDualSpan P A
        rwa [← betaPooledCovector_dual P (e j)]
      · exact Submodule.subset_span ⟨i,hi,rfl⟩
    · exact Submodule.span_mono (Set.image_mono (by intro i hi; exact mem_insert_of_mem hi))
  have hf := congrArg (fun W : Submodule (BetaJetField k C J) _ => finrank (BetaJetField k C J) W) hins
  change finrank (BetaJetField k C J) (betaPooledDualSpan (betaJetGenericPool k C J) _) =
    finrank (BetaJetField k C J) (betaPooledDualSpan (betaJetGenericPool k C J) _) at hf
  rw [betaJetGenericDualSpan_finrank,betaJetGenericDualSpan_finrank,
    card_insert_of_notMem (betaPooledPrior_omit e node j),
    min_eq_left (by omega : A.card+1 ≤ Fintype.card J), min_eq_left (by omega : A.card ≤ Fintype.card J)] at hf
  omega

open scoped Classical in
theorem betaGenericRowPivot_gain (e : Fin 4 ≃ Fin 4) (node : Fin 4 → Bool) (j : Fin 4)
    (hd : 4 ≤ Fintype.card J) (Θ : Submodule (BetaJetField k C J) (Dual _ (J → BetaJetField k C J))) :
    let P := betaJetGenericPool k C J
    let A := betaPooledPriorLabels (C := C) e node j
    let f := betaPooledCovector P (e j)
    finrank (BetaJetField k C J) (Θ ⊓ betaPooledDualSpan P (insert (.inr (e j)) A) :
      Submodule (BetaJetField k C J) (Dual _ (J → BetaJetField k C J))) =
      finrank (BetaJetField k C J) (Θ ⊓ betaPooledDualSpan P A :
        Submodule (BetaJetField k C J) (Dual _ (J → BetaJetField k C J))) +
        if f ∈ Θ ⊔ betaPooledDualSpan P A then 1 else 0 := by
  classical
  let P := betaJetGenericPool k C J
  let A := betaPooledPriorLabels (C := C) e node j
  let f := betaPooledCovector P (e j)
  have he : betaPooledDualSpan P (insert (.inr (e j)) A) =
      betaPooledDualSpan P A ⊔ Submodule.span (BetaJetField k C J) {f} := by
    unfold betaPooledDualSpan
    rw [Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert]
    rw [← betaPooledCovector_dual P (e j), sup_comm]
  change finrank (BetaJetField k C J) (Θ ⊓ betaPooledDualSpan P (insert (.inr (e j)) A) :
    Submodule (BetaJetField k C J) (Dual _ (J → BetaJetField k C J))) = _
  rw [he]
  apply betaRowAtom_prefixGain
  rw [← betaPooledPrior_span]
  exact betaGenericPrior_new e node j hd

end

end CatalanCore.Uniform.Content.Generic.UR
