module

public import CatalanCore.Uniform.Content.Generic.TieCorank
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module Finset

section

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

def betaCoordinateMask (S : Finset J) : Submodule k (J → k) where
  carrier := {v | ∀ j ∉ S, v j = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j hj; change x j + y j = 0; rw [hx j hj,hy j hj,zero_add]
  smul_mem' := by intro c v hv j hj; simp [hv j hj]

noncomputable def betaCoordinateMaskEquiv (S : Finset J) :
    betaCoordinateMask (k := k) S ≃ₗ[k] (S → k) where
  toFun v j := (v : J → k) j
  invFun x := ⟨fun j => if hj : j ∈ S then x ⟨j,hj⟩ else 0,
    fun j hj => by simp [hj]⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · simp [hj]
    · have hv := v.property j hj
      simpa [hj] using hv.symm
  right_inv x := by funext j; simp [j.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem betaCoordinateMask_finrank (S : Finset J) :
    finrank k (betaCoordinateMask (k := k) S) = S.card := by
  rw [(betaCoordinateMaskEquiv S).finrank_eq]
  simp [Module.finrank_pi]

def betaCoordinateRestriction (S : Finset J) : (J → k) →ₗ[k] (S → k) :=
  LinearMap.pi (fun j => LinearMap.proj j.val)

theorem betaCoordinateRestriction_ker (S : Finset J) :
    (betaCoordinateRestriction (k := k) S).ker = betaCoordinateMask Sᶜ := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro h j hj
    have hS : j ∈ S := by simpa using hj
    exact congrFun h ⟨j,hS⟩
  · intro h
    funext j
    exact h j.val (by simp [j.property])

/-- Support dimensions of the comb's row space follow from ranks of
the complementary coordinate restrictions. -/
theorem betaCoordinateMask_range_dim {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (B : V →ₗ[k] (J → k)) (S : Finset J) (r : ℕ)
    (hr : finrank k B.range = r)
    (hproj : finrank k ((betaCoordinateRestriction (k := k) Sᶜ).comp B).range = min r Sᶜ.card) :
    finrank k (B.range ⊓ betaCoordinateMask S : Submodule k (J → k)) = r - Sᶜ.card := by
  let π := betaCoordinateRestriction (k := k) Sᶜ
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker π B.range
  have hm : B.range.map π = (π.comp B).range := by
    rw [LinearMap.range_comp]
  rw [hm,hproj,hr,betaCoordinateRestriction_ker,compl_compl] at h
  omega

/-- The dual support dimensions use the ranks of the selected
covectors rather than the complementary ones. -/
theorem betaCoordinateMask_ker_dim {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (B : (J → k) →ₗ[k] V) (S : Finset J) (r : ℕ)
    (hr : finrank k ((betaCoordinateMask (k := k) S).map B) = min S.card r) :
    finrank k (B.ker ⊓ betaCoordinateMask S : Submodule k (J → k)) = S.card - r := by
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker B
    (betaCoordinateMask (k := k) S)
  rw [betaCoordinateMask_finrank,hr] at h
  rw [inf_comm]
  exact (Nat.eq_sub_of_add_eq (by omega : finrank k (betaCoordinateMask S ⊓ B.ker : Submodule k (J → k)) + min S.card r = S.card)).trans (by omega)

/-- Projection to one group of coordinates within a fixed support
subtracts exactly the dimensions supported on the other coordinates. -/
theorem betaCoordinateMask_project_dim (U : Submodule k (J → k)) (S C : Finset J) :
    finrank k ((U ⊓ betaCoordinateMask S).map (betaCoordinateRestriction (k := k) C)) =
      finrank k (U ⊓ betaCoordinateMask S : Submodule k (J → k)) -
        finrank k (U ⊓ betaCoordinateMask (S \ C) : Submodule k (J → k)) := by
  let L := betaCoordinateRestriction (k := k) C
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker L (U ⊓ betaCoordinateMask S)
  have he : (U ⊓ betaCoordinateMask S) ⊓ betaCoordinateMask Cᶜ =
      U ⊓ betaCoordinateMask (S \ C) := by
    rw [inf_assoc]
    congr 1
    ext v
    constructor
    · rintro ⟨hs,hc⟩ j hj
      by_cases hs' : j ∈ S
      · have hjC : j ∈ C := by simpa [Finset.mem_sdiff,hs'] using hj
        exact hc j (by simp [hjC])
      · exact hs j hs'
    · intro h
      exact ⟨fun j hj => h j (by simp [hj]),fun j hj => h j (fun he => (Finset.mem_sdiff.mp he).2 (by simpa using hj))⟩
  rw [betaCoordinateRestriction_ker,he] at h
  exact Nat.eq_sub_of_add_eq h.symm

end

end CatalanCore.Uniform.Content.Generic.UR
