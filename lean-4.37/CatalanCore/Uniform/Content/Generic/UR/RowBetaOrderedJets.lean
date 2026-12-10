module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGenericFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Module.Finite k V] [Fintype I]

/-- Reindexing the covectors and their orders permutes the global
equations and leaves the fibre-section kernel unchanged. -/
theorem betaGlobalJetMap_reindex (W : I → Submodule k V) (L : Fin 4 → Module.Dual k V)
    (m : Fin 4 → ℕ) (weight : Bool → ℕ → I → k) (node : Fin 4 → Bool) (e : Fin 4 ≃ Fin 4) :
    (betaGlobalJetMap W (L ∘ e) (m ∘ e) (fun a => weight (node (e a.1)) a.2.val)).ker =
      (betaGlobalJetMap W L m (fun a => weight (node a.1) a.2.val)).ker := by
  ext v
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, betaGlobalJetMap_apply]
  constructor
  · intro h a
    let j : Fin 4 := e.symm a.1
    have hj : e j = a.1 := e.apply_symm_apply a.1
    let t : Fin ((m ∘ e) j) := ⟨a.2.val, by change a.2.val < m (e j); rw [hj]; exact a.2.isLt⟩
    simpa only [Function.comp_apply,j,t,hj] using h ⟨j,t⟩
  · intro h a
    exact h ⟨e a.1,a.2⟩

/-- A set of pivot covectors in ordered position gives the constant
R-side Euler bound for the original pooled coefficient matrix. -/
theorem betaPooledOrderedRowAtom {C J : Type*} [DecidableEq I] [Fintype J]
    [DecidableEq C] [DecidableEq J]
    (P : Matrix (C ⊕ Fin 4) J k) (A : I → Finset C)
    (Θ : Submodule k (Module.Dual k (J → k))) (node : Fin 4 → Bool)
    (m : Fin 4 → ℕ) (w : Bool → ℕ → I → k) (e : Fin 4 ≃ Fin 4) (kept : Finset (Fin 4))
    (horder : ∀ i j : Fin 4, i.val < j.val → node (e i) = node (e j) → m (e j) ≤ m (e i))
    (hpivot : ∀ j ∉ kept, betaPooledCovector P (e j) ∈
      Θ ⊔ betaPriorCovectors (betaPooledCovector P ∘ e) (node ∘ e) j) :
    (∑ i, (Fintype.card J -
      finrank k (betaPooledDualSpan P ((A i).image Sum.inl) ⊔ Θ : Submodule k (Module.Dual k (J → k))))) -
      ∑ j ∈ kept, m (e j) ≤
      finrank k (betaPooledJetMatrix P A m (fun a => w (node a.1) a.2.val)).mulVecLin.ker := by
  let Λ := fun i => betaPooledDualSpan P ((A i).image Sum.inl)
  let L := betaPooledCovector P
  let W := fun i => (Λ i).dualCoannihilator
  have hW : W = fun i => betaPooledLocalSpace P (A i) :=
    funext fun i => betaPooledDualSpan_local P (A i)
  have he := betaRowAtom_constantBound Λ Θ (L ∘ e) (node ∘ e) (m ∘ e) w kept horder hpivot
  calc
    _ ≤ finrank k (betaGlobalJetMap W (L ∘ e) (m ∘ e) (fun a => w (node (e a.1)) a.2.val)).ker := by
      simpa only [Function.comp_apply,Module.finrank_pi] using he
    _ = finrank k (betaGlobalJetMap W L m (fun a => w (node a.1) a.2.val)).ker :=
      congrArg (fun U : Submodule k (∀ i, W i) => finrank k U) (betaGlobalJetMap_reindex W L m w node e)
    _ ≤ _ := by
      rw [hW]
      exact betaPooledSection_kernel P A m (fun a => w (node a.1) a.2.val)

end

end CatalanCore.Uniform.Content.Generic.UR
