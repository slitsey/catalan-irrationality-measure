module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLevelBasis

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

section

variable {k : Type*} [Field k] {h p : ℕ}

/-- The level load records the weighted prefix level on each residue class. -/
def lownerLevelLoad (label : Fin h → Fin p) (V : Fin h → k) (c : k) :
    (Fin h → k) →ₗ[k] (Fin p → k) where
  toFun x σ := ∑ i : Fin h, if label i = σ then (V i - c) * x i else 0
  map_add' x y := by
    ext σ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' a x := by
    ext σ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_left_comm]

/-- The column kernel restricted to a level on every residue class.
The row version is obtained by transposing the first digit. -/
def lownerLevelSpace (A : Matrix (Fin h) (Fin h) k) (label : Fin h → Fin p)
    (V : Fin h → k) (c : k) : Submodule k (Fin h → k) :=
  LinearMap.ker A.mulVecLin ⊓ LinearMap.ker (lownerLevelLoad label V c)

theorem lownerLevelSpace_kernel (A : Matrix (Fin h) (Fin h) k) (label : Fin h → Fin p)
    (V : Fin h → k) (c : k) :
    lownerLevelSpace A label V c ≤ LinearMap.ker A.mulVecLin :=
  inf_le_left

theorem lownerLevelSpace_load (A : Matrix (Fin h) (Fin h) k) (label : Fin h → Fin p)
    (V : Fin h → k) (c : k) {x : Fin h → k} (hx : x ∈ lownerLevelSpace A label V c)
    (σ : Fin p) : (∑ i : Fin h, if label i = σ then (V i - c) * x i else 0) = 0 := by
  change x ∈ LinearMap.ker A.mulVecLin ∧ x ∈ LinearMap.ker (lownerLevelLoad label V c) at hx
  have hload := hx.2
  exact congrFun (LinearMap.mem_ker.mp hload) σ

end
end CatalanCore.Uniform.Content.Generic.UR
