module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module

section

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Finite k V] [Fintype ι]

/-- The comb equations in the constant subsystem with coefficient
space `V`. At each residue the image must lie in the indicated fibre. -/
def betaSectionConditions (e : ι → V →ₗ[k] W) (F : ι → Submodule k W) :
    V →ₗ[k] (∀ i, W ⧸ F i) :=
  LinearMap.pi fun i => (F i).mkQ.comp (e i)

theorem betaSectionConditions_mem (e : ι → V →ₗ[k] W) (F : ι → Submodule k W) (v : V) :
    v ∈ LinearMap.ker (betaSectionConditions e F) ↔ ∀ i, e i v ∈ F i := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have hei := congrFun h i
    exact (Submodule.Quotient.mk_eq_zero _).mp hei
  · intro h
    funext i
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h i)

/-- The finite form of Lemma S. The codimensions of the fibre
modifications bound the number of independent conditions on global sections. -/
theorem betaSectionCount (e : ι → V →ₗ[k] W) (F : ι → Submodule k W) :
    finrank k V - ∑ i, (finrank k W - finrank k (F i)) ≤
      finrank k (LinearMap.ker (betaSectionConditions e F)) := by
  let T := betaSectionConditions e F
  have ht := T.finrank_range_add_finrank_ker
  have hq (i : ι) : finrank k (W ⧸ F i) = finrank k W - finrank k (F i) := by
    have h := (F i).finrank_quotient_add_finrank
    omega
  have hT : finrank k (LinearMap.range T) ≤ ∑ i, (finrank k W - finrank k (F i)) := by
    have hle := Submodule.finrank_le (LinearMap.range T)
    rw [Module.finrank_pi_fintype] at hle
    simpa only [hq] using hle
  change _ ≤ finrank k T.ker
  omega

end

end CatalanCore.Uniform.Content.Generic.UR
