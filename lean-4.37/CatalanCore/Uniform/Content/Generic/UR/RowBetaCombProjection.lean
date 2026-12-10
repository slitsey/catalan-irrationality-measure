module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGenericFibre
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCoordinateMasks

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {k C J : Type*} [Field k] [Fintype J] [DecidableEq C] [DecidableEq J]

def betaPooledOutputOn (M : Matrix (C ⊕ Fin 4) J k) (B : Finset (Fin 4)) :
    (J → k) →ₗ[k] (B → k) :=
  LinearMap.pi fun j => betaPooledCovector M j.val

private theorem betaPooledOutputOn_kernel (M : Matrix (C ⊕ Fin 4) J k) (B : Finset (Fin 4)) :
    (betaPooledOutputOn M B).ker =
      (betaPooledDualSpan M (B.image Sum.inr)).dualCoannihilator := by
  ext v
  rw [LinearMap.mem_ker,Submodule.mem_dualCoannihilator]
  constructor
  · intro h f hf
    let T := LinearMap.ker (Module.Dual.eval k (J → k) v)
    have he : betaPooledDualSpan M (B.image Sum.inr) ≤ T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      have ha' : a ∈ B.image (Sum.inr : Fin 4 → C ⊕ Fin 4) := ha
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ha'
      subst a
      change dotProductEquiv k J (M.row (.inr j)) ∈
        LinearMap.ker (Module.Dual.eval k (J → k) v)
      rw [← betaPooledCovector_dual M j, LinearMap.mem_ker, Module.Dual.eval_apply]
      exact congrFun h ⟨j,hj⟩
    exact LinearMap.mem_ker.mp (he hf)
  · intro h
    funext j
    have hmem : dotProductEquiv k J (M.row (.inr j.val)) ∈ betaPooledDualSpan M (B.image Sum.inr) :=
      Submodule.subset_span ⟨.inr j.val,mem_image_of_mem _ j.property,rfl⟩
    change betaPooledCovector M j.val v = 0
    rw [betaPooledCovector_dual M j.val]
    exact h _ hmem

/-- The reduced generic pool pays precisely one rank for each distinct
row or output condition until its ambient dimension is exhausted. -/
theorem betaGenericCombKernel_dim (A : Finset C) (B : Finset (Fin 4)) :
    let K := BetaJetField k C J
    let P := betaJetGenericPool k C J
    let F := betaPooledLocalSpace P A
    finrank K (F ⊓ (betaPooledOutputOn P B).ker : Submodule K (J → K)) =
      Fintype.card J-(A.card+B.card) := by
  let K := BetaJetField k C J
  let P := betaJetGenericPool k C J
  have hu : ((A.image (Sum.inl : C → C ⊕ Fin 4)) ∪ B.image Sum.inr).card = A.card+B.card := by
    rw [Finset.card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
    rw [Finset.disjoint_left]
    rintro _ ha hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,hb⟩ := mem_image.mp hb
    cases hb
  change finrank K (betaPooledLocalSpace P A ⊓ (betaPooledOutputOn P B).ker : Submodule K (J → K)) = _
  rw [← betaPooledDualSpan_local, betaPooledOutputOn_kernel, ← Submodule.dualCoannihilator_sup_eq,
    ← betaJetGenericDualSpan_union]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (betaPooledDualSpan P (A.image Sum.inl ∪ B.image Sum.inr))
  rw [betaJetGenericDualSpan_finrank,hu,Module.finrank_pi] at h
  change min (A.card+B.card) (Fintype.card J) +
    finrank K (betaPooledDualSpan P (A.image Sum.inl ∪ B.image Sum.inr)).dualCoannihilator =
    Fintype.card J at h
  change finrank K (betaPooledDualSpan P (A.image Sum.inl ∪ B.image Sum.inr)).dualCoannihilator = _
  omega

/-- The image of the active row annihilator in any set of covector
coordinates has the dimension difference given by the two rank counts. -/
theorem betaGenericCombImage_dim (A : Finset C) (B : Finset (Fin 4)) :
    let K := BetaJetField k C J
    let P := betaJetGenericPool k C J
    let F := betaPooledLocalSpace P A
    finrank K (F.map (betaPooledOutputOn P B)) =
      (Fintype.card J-A.card)-(Fintype.card J-(A.card+B.card)) := by
  let K := BetaJetField k C J
  let P := betaJetGenericPool k C J
  let F := betaPooledLocalSpace P A
  let L := betaPooledOutputOn P B
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker L F
  have h₁ := betaGenericCombKernel_dim (k:=k) (J:=J) A B
  have h₂ := betaGenericCombKernel_dim (k:=k) (J:=J) A ∅
  have hF : finrank K F = Fintype.card J-A.card := by
    have hz : (betaPooledOutputOn P ∅).ker = ⊤ := by
      ext x
      simp only [Submodule.mem_top, iff_true, LinearMap.mem_ker]
      funext j
      exact (Finset.notMem_empty j.val j.property).elim
    dsimp only at h₂
    rw [hz, inf_top_eq,Finset.card_empty,add_zero] at h₂
    exact h₂
  dsimp only at h₁
  change finrank K F = finrank K (F.map L)+finrank K (F ⊓ L.ker : Submodule K (J → K)) at h
  change finrank K (F ⊓ L.ker : Submodule K (J → K)) = _ at h₁
  rw [hF,h₁] at h
  exact Nat.eq_sub_of_add_eq h.symm

/-- Forcing covector coordinates to vanish before projection subtracts
the dimensions of the two exact constrained kernels. -/
theorem betaGenericCombMasked_dim (A : Finset C) (B T : Finset (Fin 4)) :
    let K := BetaJetField k C J
    let P := betaJetGenericPool k C J
    let F := betaPooledLocalSpace P A
    finrank K ((F ⊓ (betaPooledOutputOn P B).ker).map (betaPooledOutputOn P T)) =
      (Fintype.card J-(A.card+B.card))-(Fintype.card J-(A.card+(B ∪ T).card)) := by
  let K := BetaJetField k C J
  let P := betaJetGenericPool k C J
  let F := betaPooledLocalSpace P A
  let L := betaPooledOutputOn P T
  let E : Submodule K (J → K) := F ⊓ (betaPooledOutputOn P B).ker
  have he : ((betaPooledOutputOn P B).ker ⊓ L.ker : Submodule K (J → K)) =
      (betaPooledOutputOn P (B ∪ T)).ker := by
    ext x
    simp only [Submodule.mem_inf,LinearMap.mem_ker,funext_iff,Pi.zero_apply]
    constructor
    · rintro ⟨hB,hT⟩ j
      rcases Finset.mem_union.mp j.property with hj|hj
      · exact hB ⟨j.val,hj⟩
      · exact hT ⟨j.val,hj⟩
    · intro h
      exact ⟨fun i => h ⟨i.val,mem_union_left _ i.property⟩,
        fun i => h ⟨i.val,mem_union_right _ i.property⟩⟩
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker L E
  have hd := betaGenericCombKernel_dim (k:=k) (J:=J) A B
  have ht := betaGenericCombKernel_dim (k:=k) (J:=J) A (B ∪ T)
  change finrank K E = _ at hd
  change finrank K (F ⊓ (betaPooledOutputOn P (B ∪ T)).ker : Submodule K (J → K)) = _ at ht
  change finrank K E = finrank K (E.map L)+finrank K (E ⊓ L.ker : Submodule K (J → K)) at h
  dsimp only [E] at h
  rw [inf_assoc,he,ht] at h
  change finrank K E = _ at h
  rw [hd] at h
  exact Nat.eq_sub_of_add_eq h.symm

end

end CatalanCore.Uniform.Content.Generic.UR
