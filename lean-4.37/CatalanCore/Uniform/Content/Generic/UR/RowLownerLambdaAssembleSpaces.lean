module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRectangle

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section

variable {k i s : Type*} [Field k] [Fintype i] [Fintype s]

/-- Sum the selected local spaces without changing their supports. -/
def lownerLambda_spaceSum (U : s → Submodule k (i → k)) : ((t : s) → U t) →ₗ[k] (i → k) where
  toFun z := ∑ t, (z t).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem lownerLambda_spaceSum_eval (label : i → s) (U : s → Submodule k (i → k))
    (hs : ∀ t x, x ∈ U t → ∀ j, label j ≠ t → x j = 0) (z : (t : s) → U t) (j : i) :
    lownerLambda_spaceSum U z j = (z (label j)).val j := by
  classical
  change (∑ t, (z t).val) j = _
  rw [Finset.sum_apply, Finset.sum_eq_single (label j)]
  · intro t _ ht
    exact hs t _ (z t).property j (Ne.symm ht)
  · simp

theorem lownerLambda_spaceSum_injective (label : i → s) (U : s → Submodule k (i → k))
    (hs : ∀ t x, x ∈ U t → ∀ j, label j ≠ t → x j = 0) :
    Function.Injective (lownerLambda_spaceSum U) := by
  classical
  intro x y h
  funext t
  apply Subtype.ext
  funext j
  by_cases he : label j = t
  · subst t
    have hh := congrFun h j
    simpa only [lownerLambda_spaceSum_eval label U hs] using hh
  · rw [hs t _ (x t).property j he, hs t _ (y t).property j he]

theorem lownerLambda_spaceSum_finrank (label : i → s) (U : s → Submodule k (i → k))
    (hs : ∀ t x, x ∈ U t → ∀ j, label j ≠ t → x j = 0) :
    Module.finrank k (lownerLambda_spaceSum U).range = ∑ t, Module.finrank k (U t) := by
  rw [LinearMap.finrank_range_of_inj (lownerLambda_spaceSum_injective label U hs),
    Module.finrank_pi_fintype]

theorem lownerLambda_spaceSum_le (U : s → Submodule k (i → k)) (W : Submodule k (i → k))
    (h : ∀ t, U t ≤ W) : (lownerLambda_spaceSum U).range ≤ W := by
  rintro x ⟨z, rfl⟩
  exact W.sum_mem fun t _ => h t (z t).property

end

end CatalanCore.Uniform.Content.Generic.UR
