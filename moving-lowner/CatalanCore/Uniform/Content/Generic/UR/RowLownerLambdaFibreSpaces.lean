module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRectangleClasses

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section

variable {k i j s : Type*} [Field k] [Fintype i] [Fintype j] [DecidableEq s]

/-- Extend vectors on one residue fibre by zero. -/
def lownerLambda_extend_fibre (label : j → s) (a : s) :
    ({u : j // label u = a} → k) →ₗ[k] (j → k) where
  toFun x u := if h : label u = a then x ⟨u, h⟩ else 0
  map_add' x y := by
    funext u
    by_cases h : label u = a <;> simp [h]
  map_smul' b x := by
    funext u
    by_cases h : label u = a <;> simp [h]

theorem lownerLambda_extend_fibre_injective (label : j → s) (a : s) :
    Function.Injective (lownerLambda_extend_fibre (k := k) label a) := by
  intro x y h
  funext u
  simpa [lownerLambda_extend_fibre, u.property] using congrFun h u.val

theorem lownerLambda_extend_fibre_finrank (label : j → s) (a : s)
    (U : Submodule k ({u : j // label u = a} → k)) :
    Module.finrank k (U.map (lownerLambda_extend_fibre label a)) = Module.finrank k U := by
  let f := lownerLambda_extend_fibre (k := k) label a
  have he : U.map f = (f.comp U.subtype).range := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
  change Module.finrank k (U.map f) = _
  have hf : Function.Injective (f.comp U.subtype) := by
    intro x y h
    exact Subtype.ext ((lownerLambda_extend_fibre_injective label a) h)
  rw [he, LinearMap.finrank_range_of_inj hf]

theorem lownerLambda_extend_fibre_support (label : j → s) (a : s)
    (U : Submodule k ({u : j // label u = a} → k)) {x : j → k}
    (hx : x ∈ U.map (lownerLambda_extend_fibre label a)) (u : j) (hu : label u ≠ a) :
    x u = 0 := by
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
  simp [lownerLambda_extend_fibre, hu]

/-- A kernel supported on a single first-form block extends to a
kernel of the full class-diagonal first form. -/
theorem lownerLambda_extend_fibre_kernel (D : Matrix i j k) (row : i → s) (col : j → s)
    (hD : ∀ u v, row u ≠ col v → D u v = 0) (a : s)
    (U : Submodule k ({v : j // col v = a} → k))
    (hU : U ≤ (D.submatrix (fun u : {u : i // row u = a} => u.val)
      (fun v : {v : j // col v = a} => v.val)).mulVecLin.ker) :
    U.map (lownerLambda_extend_fibre col a) ≤ D.mulVecLin.ker := by
  classical
  rintro x ⟨y, hy, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext u
  change (∑ v, D u v * lownerLambda_extend_fibre col a y v) = 0
  by_cases hu : row u = a
  · have he := congrFun (LinearMap.mem_ker.mp (hU hy)) ⟨u, hu⟩
    change (∑ v : {v : j // col v = a}, D u v.val * y v) = 0 at he
    refine (Finset.sum_congr_set {v : j | col v = a} _ (fun v => D u v.val * y v)
      ?_ ?_).trans he
    · intro v hv
      change col v = a at hv
      simp [lownerLambda_extend_fibre, hv]
    · intro v hv
      change col v ≠ a at hv
      simp [lownerLambda_extend_fibre, hv]
  · apply Finset.sum_eq_zero
    intro v _
    by_cases hv : col v = a
    · rw [hD _ _ (hv.symm ▸ hu), zero_mul]
    · simp [lownerLambda_extend_fibre, hv]

end

end CatalanCore.Uniform.Content.Generic.UR
