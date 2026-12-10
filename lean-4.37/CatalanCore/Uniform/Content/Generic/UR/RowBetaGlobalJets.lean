module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSectionCount
public import Mathlib.Algebra.Module.Pi

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module

section

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Module.Finite k V] [Fintype ι]

/-- The four jet packets on a family of residue fibres. The weights
represent the scalar evaluations at the residues, including the node sign. -/
noncomputable def betaGlobalJetMap (W : ι → Submodule k V)
    (L : Fin 4 → V →ₗ[k] k) (m : Fin 4 → ℕ) (weight : (Σ j, Fin (m j)) → ι → k) :
    (∀ i, W i) →ₗ[k] ((Σ j, Fin (m j)) → k) :=
  LinearMap.pi fun a => ∑ i, weight a i • ((L a.1).comp ((W i).subtype.comp (LinearMap.proj i)))

theorem betaGlobalJetMap_apply (W : ι → Submodule k V)
    (L : Fin 4 → V →ₗ[k] k) (m : Fin 4 → ℕ) (weight : (Σ j, Fin (m j)) → ι → k)
    (v : ∀ i, W i) (a : Σ j, Fin (m j)) :
    betaGlobalJetMap W L m weight v a = ∑ i, weight a i * L a.1 (v i) := by
  simp [betaGlobalJetMap, smul_eq_mul]

/-- Counting all four packets without any pivot savings gives the
full R-side Euler lower bound. This count remains valid for dependent jets. -/
theorem betaFullJetCount (W : ι → Submodule k V)
    (L : Fin 4 → V →ₗ[k] k) (m : Fin 4 → ℕ) (weight : (Σ j, Fin (m j)) → ι → k) :
    (∑ i, finrank k (W i)) - (∑ j, m j) ≤ finrank k (LinearMap.ker (betaGlobalJetMap W L m weight)) := by
  let T := betaGlobalJetMap W L m weight
  have hT := T.finrank_range_add_finrank_ker
  have hdim := Submodule.finrank_le (LinearMap.range T)
  rw [Module.finrank_pi_fintype] at hT
  rw [Module.finrank_pi, Fintype.card_sigma] at hdim
  simp only [Fintype.card_fin] at hdim
  change _ ≤ finrank k T.ker
  omega

end

end CatalanCore.Uniform.Content.Generic.UR
