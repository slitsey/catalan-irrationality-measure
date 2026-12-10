module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaActualKernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset Module CatalanMeasure.Parametric

noncomputable section

variable {k I C J D : Type*} [Field k] [Fintype I] [Fintype J] [Fintype D] [DecidableEq I]

private theorem betaPooledJetKernel_iff (M : Matrix (C ⊕ Fin 4) J k) (A : I → Finset C)
    (m : Fin 4 → ℕ) (w : (Σ j, Fin (m j)) → I → k) (v : I × J → k) :
    v ∈ (betaPooledJetMatrix M A m w).mulVecLin.ker ↔
      (∀ i : I, ∀ a ∈ A i, ∑ b, M (.inl a) b * v (i,b) = 0) ∧
      (∀ j, ∑ i : I, w j i * ∑ b, M (.inr j.1) b * v (i,b) = 0) := by
  classical
  let P := betaPooledJetMatrix M A m w
  have hl (i : I) (a : A i) :
      P.mulVecLin v (.inl ⟨i,a⟩) = ∑ b, M (.inl a.val) b * v (i,b) := by
    simp only [P, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, betaPooledJetMatrix,
      Matrix.of_apply, Fintype.sum_prod_type]
    rw [sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hg (j : Σ j, Fin (m j)) :
      P.mulVecLin v (.inr j) = ∑ i : I, w j i * ∑ b, M (.inr j.1) b * v (i,b) := by
    simp only [P, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, betaPooledJetMatrix,
      Matrix.of_apply, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  rw [LinearMap.mem_ker]
  change P.mulVecLin v = 0 ↔ _
  constructor
  · intro h
    exact ⟨fun i a ha => by rw [← hl i ⟨a,ha⟩,h]; rfl, fun j => by rw [← hg j,h]; rfl⟩
  · rintro ⟨h₁,h₂⟩
    funext e
    rcases e with ⟨i,a⟩ | j
    · exact (hl i a).trans (h₁ i a.val a.property)
    · exact (hg j).trans (h₂ j)

private def betaPooledPullback (M : Matrix (C ⊕ Fin 4) J k) (T : (D → k) →ₗ[k] (J → k)) :
    Matrix (C ⊕ Fin 4) D k := by
  classical
  exact Matrix.of fun a b => ∑ q, M a q * T (Pi.single b 1) q

private theorem betaPooledPullback_eval (M : Matrix (C ⊕ Fin 4) J k) (T : (D → k) →ₗ[k] (J → k))
    (v : D → k) (a : C ⊕ Fin 4) :
    ∑ b, betaPooledPullback M T a b*v b = ∑ q, M a q * T v q := by
  classical
  let L : (J → k) →ₗ[k] k := ∑ q : J, M a q • LinearMap.proj q
  have hsingle (b : D) : v b • Pi.single b (1 : k) = Pi.single b (v b) := by
    rw [← Pi.single_smul]
    simp [smul_eq_mul]
  have hs : (∑ b : D, v b • Pi.single b (1 : k)) = v := by
    simp only [hsingle]
    exact LinearMap.sum_single_apply (φ := fun _ : D => k) (v := v)
  have h := congrArg (L.comp T) hs
  simpa only [map_sum,map_smul,LinearMap.comp_apply,L,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul, betaPooledPullback,Matrix.of_apply,mul_comm] using h

private def betaPooledProductMap (T : (D → k) →ₗ[k] (J → k)) :
    (I × D → k) →ₗ[k] (I × J → k) :=
  LinearMap.pi fun a => (LinearMap.proj a.2).comp (T.comp (LinearMap.pi fun b => LinearMap.proj (a.1,b)))

private theorem betaPooledProductMap_injective {T : (D → k) →ₗ[k] (J → k)}
    (hT : Function.Injective T) : Function.Injective (betaPooledProductMap (I := I) T) := by
  intro v w h
  funext a
  have he : T (fun b => v (a.1,b)) = T (fun b => w (a.1,b)) := by
    funext j
    exact congrFun h (a.1,j)
  exact congrFun (hT he) a.2

/-- Restriction to an injective parametrization preserves the common
constraints and all global packets, yielding the kernel comparison. -/
private theorem betaPooledRestrict {C₀ C₁ : Type*}
    (M : Matrix ((C₀ ⊕ C₁) ⊕ Fin 4) J k) (A : I → Finset (C₀ ⊕ C₁))
    (B : I → Finset C₁) (m : Fin 4 → ℕ) (w : (Σ j, Fin (m j)) → I → k)
    (T : (D → k) →ₗ[k] (J → k)) (hT : Function.Injective T)
    (hcommon : ∀ a : C₀, ∀ v : D → k, ∑ q, M (.inl (.inl a)) q * T v q = 0)
    (hactive : ∀ i a, Sum.inr a ∈ A i → a ∈ B i) :
    ∃ R : Matrix (C₁ ⊕ Fin 4) D k,
      finrank k (betaPooledJetMatrix R B m w).mulVecLin.ker ≤
      finrank k (betaPooledJetMatrix M A m w).mulVecLin.ker := by
  classical
  let R₀ : Matrix (C₁ ⊕ Fin 4) J k := M.submatrix (Sum.map Sum.inr id) id
  let R := betaPooledPullback R₀ T
  refine ⟨R, ?_⟩
  let F := betaPooledProductMap (I := I) T
  have hK (v : I × D → k) (hv : v ∈ (betaPooledJetMatrix R B m w).mulVecLin.ker) :
      F v ∈ (betaPooledJetMatrix M A m w).mulVecLin.ker := by
    have hh := (betaPooledJetKernel_iff R B m w v).mp hv
    apply (betaPooledJetKernel_iff M A m w (F v)).mpr
    constructor
    · intro i a ha
      cases a with
      | inl a => exact hcommon a (fun b => v (i,b))
      | inr a =>
        have he := hh.1 i a (hactive i a ha)
        change (∑ q, M (.inl (.inr a)) q * T (fun b => v (i,b)) q) = 0
        simpa only [R,betaPooledPullback_eval,R₀,Matrix.submatrix_apply,Sum.map_inl,id_eq] using he
    · intro j
      have he := hh.2 j
      change (∑ i : I, w j i * ∑ q, M (.inr j.1) q * T (fun b => v (i,b)) q) = 0
      simpa only [R,betaPooledPullback_eval,R₀,Matrix.submatrix_apply,Sum.map_inr,id_eq] using he
  let L := F.restrict hK
  exact LinearMap.finrank_le_finrank_of_injective (f := L) fun u v h =>
    Subtype.ext (betaPooledProductMap_injective hT (congrArg Subtype.val h))

/-- The common equations can be eliminated by choosing an injective
parametrization of the guaranteed dimension of their kernel. -/
theorem betaActualPool_reduce (P : Parameters) (p : ℕ) [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) :
    ∃ R : Matrix (BetaModelRow ⊕ Fin 4) (Fin (betaFiniteSignature P p).dimension) (ZMod p),
      finrank (ZMod p) (betaPooledJetMatrix R (fun s : Fin p => betaFiniteActiveAt P p s.val)
        (betaActualJetOrder P p) (betaActualJetWeight P p)).mulVecLin.ker ≤
      finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker := by
  classical
  let C₀ := BetaCommonConstraint P p
  let J := BetaPoolCoordinate P p
  let M := betaActualPool P p
  let B : Matrix C₀ J (ZMod p) := M.submatrix (fun j => .inl (.inl j)) id
  let W := B.mulVecLin.ker
  let d := (betaFiniteSignature P p).dimension
  have hC : Fintype.card C₀ = (betaPoolJ P p).card + betaPoolCompleteJets P p := by
    simp only [C₀,BetaCommonConstraint,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,
      betaPoolCompleteJets]
    omega
  have hd : d = Fintype.card J - Fintype.card C₀ := by
    have he : (Fintype.card J : ℤ) - (betaPoolJ P p).card -
        betaPoolCompleteJets P p = betaFiniteChiZero P p+3 := betaPoolCard_subCommon P hp.out.pos hn hg
    have hcast : (Fintype.card J : ℤ) - (Fintype.card C₀ : ℤ) = betaFiniteChiZero P p+3 := by
      rw [hC,Nat.cast_add]
      omega
    change (betaFiniteChiZero P p+3).toNat = _
    rw [← hcast]
    omega
  have hdim : d ≤ finrank (ZMod p) W := by
    have he := B.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin, Module.finrank_pi] at he
    have hr := B.rank_le_card_height
    change B.rank + finrank (ZMod p) W = Fintype.card J at he
    omega
  let basis := Module.finBasis (ZMod p) W
  let t := fun x : Fin d => basis ((Fin.castLEEmb hdim) x)
  let L : (Fin d → ZMod p) →ₗ[ZMod p] W := (Pi.basisFun (ZMod p) (Fin d)).constr (ZMod p) t
  have hi : Function.Injective L :=
    (Pi.basisFun (ZMod p) (Fin d)).injective_constr_of_linearIndependent <|
      basis.linearIndependent.comp _ (Fin.castLEEmb hdim).injective
  let T := W.subtype.comp L
  have hT : Function.Injective T := Subtype.val_injective.comp hi
  have hc (a : C₀) (v : Fin d → ZMod p) : ∑ q, M (.inl (.inl a)) q * T v q = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp (L v).property) a
    simpa only [B, W, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply,T,LinearMap.comp_apply,Submodule.subtype_apply] using h
  exact betaPooledRestrict M (betaActualPoolActive P p) (fun s : Fin p => betaFiniteActiveAt P p s.val)
    (betaActualJetOrder P p) (betaActualJetWeight P p) T hT hc
    (fun s a => (betaActualPoolActive_mem P p s).2 a |>.mp)

end

end CatalanCore.Uniform.Content.Generic.UR
