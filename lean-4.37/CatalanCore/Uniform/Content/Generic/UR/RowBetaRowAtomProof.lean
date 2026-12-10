module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPivotOrder
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaIncidence

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module

section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Module.Finite k V] [Fintype I]

private def betaJetFibreInclusion (W U : I → Submodule k V) (h : ∀ i, W i ≤ U i) :
    (∀ i, W i) →ₗ[k] (∀ i, U i) :=
  LinearMap.pi fun i => (Submodule.inclusion (h i)).comp (LinearMap.proj i)

private theorem betaJetFibreInclusion_injective (W U : I → Submodule k V) (h : ∀ i, W i ≤ U i) :
    Function.Injective (betaJetFibreInclusion W U h) := by
  intro a b he
  funext i
  apply Subtype.ext
  exact congrArg (fun v : ∀ i, U i => (v i : V)) he

private theorem betaJetFibreInclusion_kernel (W U : I → Submodule k V) (h : ∀ i, W i ≤ U i)
    (L : Fin 4 → Module.Dual k V) (m : Fin 4 → ℕ) (w : (Σ j, Fin (m j)) → I → k) :
    finrank k (betaGlobalJetMap W L m w).ker ≤ finrank k (betaGlobalJetMap U L m w).ker := by
  let F := betaJetFibreInclusion W U h
  have hK (x : ∀ i, W i) (hx : x ∈ (betaGlobalJetMap W L m w).ker) :
      F x ∈ (betaGlobalJetMap U L m w).ker := by
    rw [LinearMap.mem_ker] at hx ⊢
    funext a
    have hh := congrFun hx a
    simp only [betaGlobalJetMap_apply] at hh ⊢
    exact hh
  let P := F.restrict hK
  have hi : Function.Injective P := by
    intro x y hxy
    apply Subtype.ext
    apply betaJetFibreInclusion_injective W U h
    exact congrArg Subtype.val hxy
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem betaRowAtom_fibre_finrank (Λ Θ : Submodule k (Module.Dual k V)) :
    finrank k (Λ.dualCoannihilator ⊓ Θ.dualCoannihilator : Submodule k V) =
      finrank k V - finrank k (Λ ⊔ Θ : Submodule k (Module.Dual k V)) := by
  rw [← Submodule.dualCoannihilator_sup_eq]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Λ ⊔ Θ)
  omega

/-- The Euler lower bound for a constant R-side subspace. Restrict
every fibre by Θ and retain just the independent jets of each node. -/
theorem betaRowAtom_constantBound (Λ : I → Submodule k (Module.Dual k V))
    (Θ : Submodule k (Module.Dual k V)) (L : Fin 4 → Module.Dual k V)
    (node : Fin 4 → Bool) (m : Fin 4 → ℕ) (w : Bool → ℕ → I → k) (kept : Finset (Fin 4))
    (horder : ∀ i j : Fin 4, i.val < j.val → node i = node j → m j ≤ m i)
    (hpivot : ∀ j ∉ kept, L j ∈ Θ ⊔ betaPriorCovectors L node j) :
    (∑ i, (finrank k V - finrank k (Λ i ⊔ Θ : Submodule k (Module.Dual k V)))) -
        ∑ j ∈ kept, m j ≤
      finrank k (betaGlobalJetMap (fun i => (Λ i).dualCoannihilator)
        L m (fun a => w (node a.1) a.2.val)).ker := by
  let W : I → Submodule k V := fun i => (Λ i).dualCoannihilator ⊓ Θ.dualCoannihilator
  have h := betaPivotOrder_count W Θ L node m w kept (fun _ => inf_le_right) horder hpivot
  simp only [W, betaRowAtom_fibre_finrank] at h
  exact h.trans (betaJetFibreInclusion_kernel W (fun i => (Λ i).dualCoannihilator)
    (fun _ => inf_le_left) L m (fun a => w (node a.1) a.2.val))

open scoped Classical in
/-- The difference of the two prefix intersection dimensions
records exactly whether the new covector is redundant modulo Θ. -/
theorem betaRowAtom_prefixGain (Θ R : Submodule k (Module.Dual k V)) (f : Module.Dual k V)
    (hf : f ∉ R) :
    finrank k (Θ ⊓ (R ⊔ Submodule.span k {f}) : Submodule k (Module.Dual k V)) =
      finrank k (Θ ⊓ R : Submodule k (Module.Dual k V)) + if f ∈ Θ ⊔ R then 1 else 0 := by
  have hr : finrank k (R ⊔ Submodule.span k {f} : Submodule k (Module.Dual k V)) =
      finrank k R + 1 := Submodule.finrank_sup_span_singleton hf
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq Θ R
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq Θ (R ⊔ Submodule.span k {f})
  rw [← sup_assoc, hr] at h₂
  split_ifs with he
  · have hle : Submodule.span k {f} ≤ Θ ⊔ R := (Submodule.span_singleton_le_iff_mem _ _).mpr he
    rw [sup_eq_left.mpr hle] at h₂
    omega
  · rw [Submodule.finrank_sup_span_singleton he] at h₂
    omega

end

end CatalanCore.Uniform.Content.Generic.UR
