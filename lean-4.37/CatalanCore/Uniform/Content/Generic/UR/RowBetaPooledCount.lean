module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPooledJets

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Module

section

variable {k I C J : Type*} [Field k] [Fintype I] [Fintype J] [DecidableEq I]

def betaPooledLocalMatrix (pool : Matrix (C ⊕ Fin 4) J k) (A : Finset C) : Matrix A J k :=
  pool.submatrix (fun r : A => Sum.inl r.val) id

def betaPooledLocalSpace (pool : Matrix (C ⊕ Fin 4) J k) (A : Finset C) :
    Submodule k (J → k) := LinearMap.ker (betaPooledLocalMatrix pool A).mulVecLin

noncomputable def betaPooledCovector (pool : Matrix (C ⊕ Fin 4) J k) (j : Fin 4) :
    (J → k) →ₗ[k] k := ∑ a : J, pool (Sum.inr j) a • LinearMap.proj a

theorem betaPooledCovector_eval (pool : Matrix (C ⊕ Fin 4) J k) (j : Fin 4) (v : J → k) :
    betaPooledCovector pool j v = ∑ a : J, pool (Sum.inr j) a * v a := by
  simp [betaPooledCovector, smul_eq_mul]

theorem betaPooledLocalSpace_finrank (pool : Matrix (C ⊕ Fin 4) J k) (A : Finset C) :
    finrank k (betaPooledLocalSpace pool A) = Fintype.card J - (betaPooledLocalMatrix pool A).rank := by
  have h := (betaPooledLocalMatrix pool A).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
  unfold betaPooledLocalSpace
  omega

def betaPooledAssemble (W : I → Submodule k (J → k)) : (∀ i, W i) →ₗ[k] (I × J → k) :=
  LinearMap.pi fun ij => (LinearMap.proj ij.2).comp ((W ij.1).subtype.comp (LinearMap.proj ij.1))

theorem betaPooledAssemble_injective (W : I → Submodule k (J → k)) :
    Function.Injective (betaPooledAssemble W) := by
  intro v w h
  funext i
  apply Subtype.ext
  funext j
  exact congrFun h (i,j)

theorem betaPooledAssemble_to_kernel (pool : Matrix (C ⊕ Fin 4) J k) (A : I → Finset C)
    (m : Fin 4 → ℕ) (weight : (Σ j, Fin (m j)) → I → k)
    (v : ∀ i, betaPooledLocalSpace pool (A i))
    (hv : v ∈ LinearMap.ker (betaGlobalJetMap (fun i => betaPooledLocalSpace pool (A i))
      (betaPooledCovector pool) m weight)) :
    betaPooledAssemble (fun i => betaPooledLocalSpace pool (A i)) v ∈
      LinearMap.ker (betaPooledJetMatrix pool A m weight).mulVecLin := by
  rw [LinearMap.mem_ker] at hv ⊢
  funext a
  simp only [Pi.zero_apply]
  rcases a with r | j
  · have h := congrFun (LinearMap.mem_ker.mp (v r.1).property) r.2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, betaPooledJetMatrix, Matrix.of_apply,
      betaPooledAssemble, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r.1]
    · simpa [Matrix.mulVec, dotProduct, betaPooledLocalMatrix] using h
    · intro i _ hn
      simp [hn]
    · simp
  · have h := congrFun hv j
    rw [betaGlobalJetMap_apply] at h
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, betaPooledJetMatrix, Matrix.of_apply,
      betaPooledAssemble, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    simpa only [betaPooledCovector_eval, Pi.zero_apply] using h

/-- The full R-side Euler bound for the actual pooled matrix. -/
theorem betaPooledFullCount (pool : Matrix (C ⊕ Fin 4) J k) (A : I → Finset C)
    (m : Fin 4 → ℕ) (weight : (Σ j, Fin (m j)) → I → k) :
    (∑ i, (Fintype.card J - (betaPooledLocalMatrix pool (A i)).rank)) - (∑ j, m j) ≤
      finrank k (LinearMap.ker (betaPooledJetMatrix pool A m weight).mulVecLin) := by
  let W := fun i => betaPooledLocalSpace pool (A i)
  let G := betaGlobalJetMap W (betaPooledCovector pool) m weight
  let target := LinearMap.ker (betaPooledJetMatrix pool A m weight).mulVecLin
  let P : G.ker →ₗ[k] target := (betaPooledAssemble W).restrict
    (fun v hv => betaPooledAssemble_to_kernel pool A m weight v hv)
  have hi : Function.Injective P := by
    intro x y h
    apply Subtype.ext
    apply betaPooledAssemble_injective W
    exact congrArg Subtype.val h
  have h := betaFullJetCount W (betaPooledCovector pool) m weight
  simp only [W, betaPooledLocalSpace_finrank] at h
  exact h.trans (LinearMap.finrank_le_finrank_of_injective hi)

end

end CatalanCore.Uniform.Content.Generic.UR
