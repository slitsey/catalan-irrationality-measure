module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombSpaces
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombProjection

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module Matrix

noncomputable section

variable {k C J : Type*} [Field k] [Fintype J] [DecidableEq C] [DecidableEq J]

def betaCombFibre (M : Matrix (C ⊕ Fin 4) J k) (A : Finset C) : Submodule k (Fin 4 → k) :=
  (betaPooledLocalSpace M A).map (betaCombPooledOutput M)

def betaCombPlusLabels (T : Finset (Fin 3)) : Finset (Fin 4) :=
  T.map Fin.castSuccEmb

def betaCombMinusConstraint (ε : Bool) : Finset (Fin 4) :=
  if ε then ∅ else {3}

theorem betaCombFibre_antitone (M : Matrix (C ⊕ Fin 4) J k) :
    Antitone (betaCombFibre M) := by
  intro A B h
  apply Submodule.map_mono
  intro v hv
  rw [betaPooledLocalSpace,LinearMap.mem_ker] at hv ⊢
  funext a
  exact congrFun hv ⟨a.val,h a.property⟩

theorem betaCombPlusFibre_mono {W₁ W₂ : Submodule k (Fin 4 → k)} (ε : Bool) (h : W₁ ≤ W₂) :
    betaCombPlusFibre ε W₁ ≤ betaCombPlusFibre ε W₂ :=
  Submodule.map_mono (inf_le_inf h le_rfl)

private theorem betaCombFibre_masked (M : Matrix (C ⊕ Fin 4) J k) (A : Finset C)
    (B T : Finset (Fin 4)) :
    ((betaCombFibre M A ⊓ (betaCoordinateRestriction B).ker).map (betaCoordinateRestriction T)) =
      ((betaPooledLocalSpace M A ⊓ (betaPooledOutputOn M B).ker).map (betaPooledOutputOn M T)) := by
  let L := betaCombPooledOutput M
  have ev (F : Finset (Fin 4)) : (betaCoordinateRestriction F).comp L = betaPooledOutputOn M F := rfl
  ext y
  constructor
  · rintro ⟨x,⟨⟨v,hv,rfl⟩,hx⟩,rfl⟩
    exact ⟨v,⟨hv,by
      have hz : betaCoordinateRestriction B (L v) = 0 := LinearMap.mem_ker.mp hx
      apply LinearMap.mem_ker.mpr
      rw [← ev]
      exact hz⟩,by rw [← ev]; rfl⟩
  · rintro ⟨v,⟨hv,hB⟩,rfl⟩
    refine ⟨L v,⟨⟨v,hv,rfl⟩,?_⟩,?_⟩
    · apply LinearMap.mem_ker.mpr
      have hz : betaPooledOutputOn M B v = 0 := LinearMap.mem_ker.mp hB
      rwa [← ev] at hz
    · rw [← ev]; rfl

private theorem betaCombMinusConstraint_ker (ε : Bool) :
    (betaCoordinateRestriction (k := k) (betaCombMinusConstraint ε)).ker =
      if ε then ⊤ else (betaMinusProjection (K := k)).ker := by
  cases ε
  · ext v
    simp only [betaCombMinusConstraint,↓reduceIte,LinearMap.mem_ker]
    constructor
    · exact fun h => congrFun h ⟨3,mem_singleton_self _⟩
    · intro h
      funext i
      have hi : i.val = 3 := mem_singleton.mp i.property
      change v i.val = 0
      rwa [hi]
  · ext v
    simp only [betaCombMinusConstraint,↓reduceIte,Submodule.mem_top,iff_true,LinearMap.mem_ker]
    funext i
    exact (notMem_empty i.val i.property).elim

private theorem betaCombPlusLabels_card (T : Finset (Fin 3)) (ε : Bool) :
    (betaCombMinusConstraint ε ∪ betaCombPlusLabels T).card =
      (betaCombMinusConstraint ε).card + T.card := by
  rw [card_union_of_disjoint]
  · simp [betaCombPlusLabels]
  · apply Finset.disjoint_left.mpr
    intro a ha h
    cases ε
    · have ha' : a = 3 := mem_singleton.mp ha
      subst a
      obtain ⟨j,_,hj⟩ := mem_map.mp h
      have he := congrArg Fin.val hj
      change j.val = 3 at he
      omega
    · exact (notMem_empty _ ha).elim

/-- On the generic fibre, every subcollection of plus coordinates
has the uniform rank after imposing the chosen row and minus equations. -/
theorem betaGenericCombPlus_projection (A : Finset C) (T : Finset (Fin 3)) (ε : Bool) :
    let K := BetaJetField k C J
    let W := betaCombFibre (betaJetGenericPool k C J) A
    finrank K ((betaCombPlusFibre ε W).map (betaCoordinateRestriction T)) =
      min T.card (Fintype.card J-(A.card + if ε then 0 else 1)) := by
  let K := BetaJetField k C J
  let W := betaCombFibre (betaJetGenericPool k C J) A
  let B := betaCombMinusConstraint ε
  let T' := betaCombPlusLabels T
  let R := LinearEquiv.funCongrLeft K K (Finset.equivMap Fin.castSuccEmb T)
  let X := W ⊓ if ε then ⊤ else (betaMinusProjection (K := K)).ker
  have e : (betaCoordinateRestriction T).comp (betaPlusProjection (K := K)) =
      R.toLinearMap.comp (betaCoordinateRestriction T') := rfl
  have hh := betaGenericCombMasked_dim (k := k) (J := J) A B T'
  dsimp only at hh
  rw [← betaCombFibre_masked] at hh
  change finrank K (((W ⊓ (betaCoordinateRestriction B).ker).map
    (betaCoordinateRestriction T'))) = _ at hh
  have hp : (X.map betaPlusProjection).map (betaCoordinateRestriction T) =
      (X.map (betaCoordinateRestriction T')).map R.toLinearMap := calc
    _ = X.map ((betaCoordinateRestriction T).comp betaPlusProjection) :=
      (Submodule.map_comp _ _ X).symm
    _ = X.map (R.toLinearMap.comp (betaCoordinateRestriction T')) := congrArg (Submodule.map · X) e
    _ = _ := Submodule.map_comp _ _ X
  change finrank K ((X.map betaPlusProjection).map (betaCoordinateRestriction T)) = _
  rw [hp]
  let Y : Submodule K ((Finset.map Fin.castSuccEmb T) → K) := X.map (betaCoordinateRestriction T')
  calc
    finrank K (Y.map R.toLinearMap) = finrank K Y := R.finrank_map_eq Y
    _ = min T.card (Fintype.card J-(A.card + if ε then 0 else 1)) := by
      unfold Y X
      rw [← betaCombMinusConstraint_ker (k := K) ε]
      change finrank K ((W ⊓ (betaCoordinateRestriction B).ker).map (betaCoordinateRestriction T')) = _
      rw [hh,betaCombPlusLabels_card]
      cases ε <;> simp [B,betaCombMinusConstraint] <;> omega

theorem betaGenericCombPlus_dim (A : Finset C) (ε : Bool) :
    let K := BetaJetField k C J
    let W := betaCombFibre (betaJetGenericPool k C J) A
    finrank K (betaCombPlusFibre ε W) =
      min 3 (Fintype.card J-(A.card + if ε then 0 else 1)) := by
  let K := BetaJetField k C J
  let W := betaCombFibre (betaJetGenericPool k C J) A
  let U := betaCombPlusFibre ε W
  let P := betaCoordinateRestriction (k := K) (univ : Finset (Fin 3))
  have hP : Function.Injective P := by
    intro f g h
    funext i
    exact congrFun h ⟨i,mem_univ i⟩
  have h := betaGenericCombPlus_projection (k := k) (J := J) A (univ : Finset (Fin 3)) ε
  have hm : finrank K (U.map P) = finrank K U := (Submodule.equivMapOfInjective P hP U).finrank_eq.symm
  change finrank K (U.map P) = _ at h
  rw [hm,card_univ,Fintype.card_fin] at h
  exact h

theorem betaGenericCombLocal_dim (A : Finset C) :
    let K := BetaJetField k C J
    let M := betaJetGenericPool k C J
    finrank K (betaPooledLocalSpace M A) = Fintype.card J-A.card := by
  let K := BetaJetField k C J
  let M := betaJetGenericPool k C J
  have h := betaGenericCombKernel_dim (k := k) (J := J) A ∅
  have hz : (betaPooledOutputOn M ∅).ker = ⊤ := by
    ext x
    simp only [Submodule.mem_top,iff_true,LinearMap.mem_ker]
    funext j
    exact (Finset.notMem_empty j.val j.property).elim
  dsimp only at h
  rw [hz,inf_top_eq,Finset.card_empty,add_zero] at h
  exact h

theorem betaGenericCombFibre_dim (A : Finset C) :
    let K := BetaJetField k C J
    finrank K (betaCombFibre (betaJetGenericPool k C J) A) =
      min 4 (Fintype.card J-A.card) := by
  let K := BetaJetField k C J
  let M := betaJetGenericPool k C J
  let W := betaCombFibre M A
  let T : Finset (Fin 4) := univ
  let R := betaCoordinateRestriction (k := K) T
  have hi : Function.Injective R := by
    intro x y h
    funext j
    exact congrFun h ⟨j,mem_univ j⟩
  have he : (W.map R) = (betaPooledLocalSpace M A).map (betaPooledOutputOn M T) := by
    change ((betaPooledLocalSpace M A).map (betaCombPooledOutput M)).map R =
      (betaPooledLocalSpace M A).map (betaPooledOutputOn M T)
    rw [← Submodule.map_comp]
    rfl
  have h := betaGenericCombImage_dim (k := k) (J := J) A T
  dsimp only at h
  rw [← he, (Submodule.equivMapOfInjective R hi W).finrank_eq.symm] at h
  simp only [T,card_univ,Fintype.card_fin] at h
  change finrank K W = min 4 (Fintype.card J-A.card)
  change finrank K W = (Fintype.card J-A.card)-(Fintype.card J-(A.card+4)) at h
  rw [h]
  omega

theorem betaGenericCombFibre_full (A : Finset C) (hA : A.card+4 ≤ Fintype.card J) :
    betaCombFibre (betaJetGenericPool k C J) A = ⊤ := by
  apply Submodule.eq_top_iff_finrank_eq.mpr
  rw [betaGenericCombFibre_dim,Module.finrank_pi,Fintype.card_fin]
  omega

theorem betaGenericCombFibre_minus_le (A : Finset C) :
    let K := BetaJetField k C J
    (if A.card+4 ≤ Fintype.card J then 1 else 0) ≤
      finrank K (betaCombFibre (betaJetGenericPool k C J) A ⊓ betaPlusProjection.ker :
        Submodule K (Fin 4 → K)) := by
  by_cases h : A.card+4 ≤ Fintype.card J
  · dsimp only
    rw [if_pos h,betaGenericCombFibre_full (k := k) A h,top_inf_eq]
    exact (betaCombPlus_ker_dim (K := BetaJetField k C J)).ge
  · simp [h]

end

end CatalanCore.Uniform.Content.Generic.UR
