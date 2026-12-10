module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaActualPool
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset OAI.InternalCatalan CatalanMeasure.Parametric

noncomputable section

def betaActualPoolForm (P : Parameters) (p : ℕ) [Fact p.Prime] :
    (BetaLocalConstraint P p ⊕ Fin 4) → BetaPoolCovector P p
  | .inl (.inl u) => betaPoolCommon P p u
  | .inl (.inr u) => betaPoolModelRow P p u
  | .inr u => betaActualPoolCovector P p u

theorem betaActualPoolForm_eval (P : Parameters) (p : ℕ) [Fact p.Prime]
    (j : BetaLocalConstraint P p ⊕ Fin 4) (v : BetaPoolVector P p) :
    ∑ a, betaActualPool P p j a * v a = betaActualPoolForm P p j v := by
  let L := betaActualPoolForm P p j
  have h (a : BetaPoolCoordinate P p) :
      betaActualPool P p j a = L (Pi.single a 1) := by
    cases j with
    | inl s => cases s <;> rfl
    | inr s => rfl
  have hsingle (a : BetaPoolCoordinate P p) : v a • Pi.single a (1 : ZMod p) = Pi.single a (v a) := by
    rw [← Pi.single_smul]
    simp [smul_eq_mul]
  have hs : (∑ a : BetaPoolCoordinate P p, v a • Pi.single a (1 : ZMod p)) = v := by
    simp only [hsingle]
    exact LinearMap.sum_single_apply (φ := fun _ : BetaPoolCoordinate P p => ZMod p) (v := v)
  have hh := congrArg L hs
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  simpa only [h,mul_comm] using hh

/-- Kernel membership in the actual coefficient matrix is exactly
the local conditions and the four global packets. -/
theorem betaActualJetKernel_iff (P : Parameters) (p : ℕ) [Fact p.Prime]
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p) :
    v ∈ (betaActualJetMatrix P p).mulVecLin.ker ↔
      (∀ s : Fin p, ∀ j ∈ betaActualPoolActive P p s,
        betaActualPoolForm P p (.inl j) (fun a => v (s,a)) = 0) ∧
      (∀ j : Fin 4, ∀ t : Fin (betaActualJetOrder P p j),
        ∑ s : Fin p, betaActualJetWeight P p ⟨j,t⟩ s *
          betaActualPoolCovector P p j (fun a => v (s,a)) = 0) := by
  classical
  let M := betaActualJetMatrix P p
  have hl (s : Fin p) (j : betaActualPoolActive P p s) :
      (M.mulVecLin v) (.inl ⟨s,j⟩) = betaActualPoolForm P p (.inl j.val) (fun a => v (s,a)) := by
    simp only [M,betaActualJetMatrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,betaPooledJetMatrix,
      Matrix.of_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · simpa only [ite_true,betaActualPoolForm_eval]
    · intro s' _ hs'
      simp [hs']
    · simp
  have hg (j : Fin 4) (t : Fin (betaActualJetOrder P p j)) :
      (M.mulVecLin v) (.inr ⟨j,t⟩) =
        ∑ s : Fin p, betaActualJetWeight P p ⟨j,t⟩ s *
          betaActualPoolCovector P p j (fun a => v (s,a)) := by
    simp only [M,betaActualJetMatrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,betaPooledJetMatrix,
      Matrix.of_apply,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,betaActualPoolForm_eval,betaActualPoolForm]
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨fun s j hj => by rw [← hl s ⟨j,hj⟩,h]; rfl,
      fun j t => by rw [← hg j t,h]; rfl⟩
  · rintro ⟨h₁,h₂⟩
    funext j
    cases j with
    | inl j => exact (hl j.1 j.2).trans (h₁ j.1 j.2 j.2.property)
    | inr j => exact (hg j.1 j.2).trans (h₂ j.1 j.2)

theorem betaActualPoolActive_mem (P : Parameters) (p : ℕ) (s : Fin p) :
    (∀ j : BetaCommonConstraint P p, Sum.inl j ∈ betaActualPoolActive P p s) ∧
    (∀ j : BetaModelRow, Sum.inr j ∈ betaActualPoolActive P p s ↔ j ∈ betaFiniteActiveAt P p s) := by
  constructor
  · intro j
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ j))
  · intro j
    simp [betaActualPoolActive]

end

end CatalanCore.Uniform.Content.Generic.UR
