module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSectionCount
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module Finset

section

variable {k U I : Type*} [Field k] [AddCommGroup U] [Module k U]
  [Module.Finite k U] [Fintype I]

/-- A constant subspace with prescribed degree layers. Its polynomial
coordinates are the coefficients in these layers. -/
noncomputable def betaCombEvaluate {m : ℕ} (D : Fin m → Submodule k U)
    (x : k) (sign : U →ₗ[k] U) : (∀ j, D j) →ₗ[k] U :=
  sign.comp (∑ j : Fin m, (x ^ j.val) • ((D j).subtype.comp (LinearMap.proj j)))

theorem betaCombEvaluate_apply {m : ℕ} (D : Fin m → Submodule k U)
    (x : k) (sign : U →ₗ[k] U) (a : ∀ j, D j) :
    betaCombEvaluate D x sign a = sign (∑ j : Fin m, (x ^ j.val) • (a j : U)) := by
  simp [betaCombEvaluate]

/-- Lemma S on the comb side. At a residue the evaluation imposes at
most the codimension of the allowed intersection in the constant space. -/
theorem betaCombLayerCount {m : ℕ} (D : Fin m → Submodule k U)
    (x : I → k) (weight : I → U →ₗ[k] U) (allow : I → Submodule k U) :
    (∑ j, finrank k (D j)) - (∑ i, (finrank k U - finrank k (allow i))) ≤
      finrank k (LinearMap.ker (betaSectionConditions
        (fun i => betaCombEvaluate D (x i) (weight i)) allow)) := by
  simpa only [Module.finrank_pi_fintype] using
    betaSectionCount (fun i => betaCombEvaluate D (x i) (weight i)) allow

end

end CatalanCore.Uniform.Content.Generic.UR
