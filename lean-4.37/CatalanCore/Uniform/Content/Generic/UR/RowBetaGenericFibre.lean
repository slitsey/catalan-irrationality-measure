module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPooledCount
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowAtomProof
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Module Finset

noncomputable section

variable {k I C J : Type*} [Field k] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def betaPooledDualSpan (P : Matrix (C ⊕ Fin 4) J k) (A : Finset (C ⊕ Fin 4)) :
    Submodule k (Module.Dual k (J → k)) :=
  Submodule.span k ((fun a => dotProductEquiv k J (P.row a)) '' (A : Set (C ⊕ Fin 4)))

theorem betaPooledDualSpan_local [DecidableEq C] (P : Matrix (C ⊕ Fin 4) J k) (A : Finset C) :
    (betaPooledDualSpan P (A.image Sum.inl)).dualCoannihilator = betaPooledLocalSpace P A := by
  ext v
  rw [Submodule.mem_dualCoannihilator, betaPooledLocalSpace, LinearMap.mem_ker]
  constructor
  · intro h
    funext a
    have hmem : dotProductEquiv k J (P.row (.inl a.val)) ∈ betaPooledDualSpan P (A.image Sum.inl) :=
      Submodule.subset_span ⟨.inl a.val, mem_image_of_mem _ a.property, rfl⟩
    exact h _ hmem
  · intro h f hf
    let K := LinearMap.ker (Module.Dual.eval k (J → k) v)
    have hK : betaPooledDualSpan P (A.image Sum.inl) ≤ K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
      subst a
      change dotProductEquiv k J (P.row (.inl b)) ∈ LinearMap.ker (Module.Dual.eval k (J → k) v)
      rw [LinearMap.mem_ker, Module.Dual.eval_apply]
      exact congrFun h ⟨b,hb⟩
    exact LinearMap.mem_ker.mp (hK hf)

theorem betaPooledCovector_dual (P : Matrix (C ⊕ Fin 4) J k) (j : Fin 4) :
    betaPooledCovector P j = dotProductEquiv k J (P.row (.inr j)) := by
  apply LinearMap.ext
  intro v
  exact betaPooledCovector_eval P j v

theorem betaPooledSection_kernel (P : Matrix (C ⊕ Fin 4) J k) (A : I → Finset C)
    (m : Fin 4 → ℕ) (w : (Σ j, Fin (m j)) → I → k) :
    finrank k (betaGlobalJetMap (fun i => betaPooledLocalSpace P (A i))
      (betaPooledCovector P) m w).ker ≤
      finrank k (betaPooledJetMatrix P A m w).mulVecLin.ker := by
  let W := fun i => betaPooledLocalSpace P (A i)
  let L := (betaPooledAssemble W).restrict (fun v hv => betaPooledAssemble_to_kernel P A m w v hv)
  exact LinearMap.finrank_le_finrank_of_injective (f := L) fun _ _ h =>
    Subtype.ext (betaPooledAssemble_injective W (congrArg Subtype.val h))

abbrev BetaJetField (k C J : Type*) [Field k] := BetaPoolField k (C ⊕ Fin 4) J

def betaJetGenericPool (k C J : Type*) [Field k] :
    Matrix (C ⊕ Fin 4) J (BetaJetField k C J) :=
  (Matrix.mvPolynomialX (C ⊕ Fin 4) J k).map (algebraMap _ _)

theorem betaJetGenericDualSpan_finrank (A : Finset (C ⊕ Fin 4)) :
    finrank (BetaJetField k C J) (betaPooledDualSpan (betaJetGenericPool k C J) A) =
      min A.card (Fintype.card J) := by
  let K := BetaJetField k C J
  let e := dotProductEquiv K J
  calc
    _ = finrank K ((betaPoolSpan (k := k) (J := J) A).map e.toLinearMap) := by
      unfold betaPooledDualSpan betaPoolSpan betaJetGenericPool
      rw [Submodule.map_span, Set.image_image]
      rfl
    _ = _ := (e.finrank_map_eq _).trans (betaPoolSpan_finrank A)

theorem betaJetGenericDualSpan_union [DecidableEq C] (A B : Finset (C ⊕ Fin 4)) :
    betaPooledDualSpan (betaJetGenericPool k C J) (A ∪ B) =
      betaPooledDualSpan (betaJetGenericPool k C J) A ⊔ betaPooledDualSpan (betaJetGenericPool k C J) B := by
  simp only [betaPooledDualSpan, Finset.coe_union, Set.image_union, Submodule.span_union]

theorem betaJetGenericDualSpan_meet [DecidableEq C] (A B : Finset (C ⊕ Fin 4)) :
    finrank (BetaJetField k C J)
      (betaPooledDualSpan (betaJetGenericPool k C J) A ⊓ betaPooledDualSpan (betaJetGenericPool k C J) B :
        Submodule _ (Module.Dual _ (J → BetaJetField k C J))) =
      min A.card (Fintype.card J) + min B.card (Fintype.card J) - min (A ∪ B).card (Fintype.card J) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (betaPooledDualSpan (betaJetGenericPool k C J) A) (betaPooledDualSpan (betaJetGenericPool k C J) B)
  rw [← betaJetGenericDualSpan_union, betaJetGenericDualSpan_finrank,
    betaJetGenericDualSpan_finrank, betaJetGenericDualSpan_finrank] at h
  omega

theorem betaJetGeneric_kernel_le [DecidableEq C] (P : Matrix (C ⊕ Fin 4) J k)
    (A : I → Finset C) (m : Fin 4 → ℕ) (w : (Σ j, Fin (m j)) → I → k) :
    finrank (BetaJetField k C J)
      (betaPooledJetMatrix (betaJetGenericPool k C J) A m
        (fun a i => algebraMap k (BetaJetField k C J) (w a i))).mulVecLin.ker ≤
      finrank k (betaPooledJetMatrix P A m w).mulVecLin.ker := by
  let K := BetaJetField k C J
  let G := betaPooledJetMatrix (betaJetGenericPool k C J) A m (fun a i => algebraMap k K (w a i))
  have h := betaPooledJetRank_specializes P A m w
  dsimp only at h
  rw [betaPooledJetMatrix_map] at h
  change (betaPooledJetMatrix P A m w).rank ≤ G.rank at h
  have hP := (betaPooledJetMatrix P A m w).mulVecLin.finrank_range_add_finrank_ker
  have hG := G.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_pi] at hP hG
  change (betaPooledJetMatrix P A m w).rank +
    finrank k (betaPooledJetMatrix P A m w).mulVecLin.ker = Fintype.card (I × J) at hP
  change G.rank + finrank K G.mulVecLin.ker = Fintype.card (I × J) at hG
  change finrank K G.mulVecLin.ker ≤ _
  omega

end

end CatalanCore.Uniform.Content.Generic.UR
