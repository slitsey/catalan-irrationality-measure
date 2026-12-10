module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaAssembleSpaces

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

/-- A class projection also on the integral lifts. The existing field
class projection is recovered when the coefficients lie in a field. -/
def lownerLambdaClassProject {R i s : Type*} [Zero R] [DecidableEq s]
    (label : i → s) (x : i → R) (t : s) : i → R :=
  fun j => if label j = t then x j else 0

theorem lownerLambdaClassProject_sum {R i s : Type*} [AddCommMonoid R] [Fintype s] [DecidableEq s]
    (label : i → s) (x : i → R) : (∑ t, lownerLambdaClassProject label x t) = x := by
  funext j
  simp [lownerLambdaClassProject]

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {v : AddValuation K (WithTop ℤ)}
  {h : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

local notation "k" => IsLocalRing.ResidueField R
local notation "re" => IsLocalRing.residue R

private theorem lownerLambda_residue_project (label : Fin h → s) (y : Fin h → R) (t : s) :
    re ∘ lownerLambdaClassProject label y t = lownerLambdaClassProject label (re ∘ y) t := by
  funext j
  by_cases h : label j = t <;> simp [lownerLambdaClassProject, h]

private theorem lownerLambda_local_from_sum (label : Fin h → s)
    (U : s → Submodule k (Fin h → k))
    (hs : ∀ t x, x ∈ U t → ∀ j, label j ≠ t → x j = 0)
    {u : Fin h → k} (hu : u ∈ (lownerLambda_spaceSum U).range) (t : s) :
    lownerLambdaClassProject label u t ∈ U t := by
  obtain ⟨z, rfl⟩ := hu
  have h : lownerLambdaClassProject label (lownerLambda_spaceSum U z) t = (z t).val := by
    funext j
    by_cases hj : label j = t
    · subst t
      simp only [lownerLambdaClassProject, ite_true, eq_self,
        lownerLambda_spaceSum_eval label U hs]
    · rw [lownerLambdaClassProject, ite_eq_right hj, hs t _ (z t).property j hj]
  rw [h]
  exact (z t).property

/-- Assemble the selected rectangle from supported local spaces. The
local pair checks cover each term of the bilinear pairing on the lifts. -/
theorem lownerLambda_rectangle_basis_by_classes
    (A : Matrix (Fin h) (Fin h) R) (row col : Fin h → s)
    (Y X : s → Submodule k (Fin h → k))
    (hY : ∀ t, Y t ≤ (A.map re).transpose.mulVecLin.ker)
    (hX : ∀ t, X t ≤ (A.map re).mulVecLin.ker)
    (hy : ∀ t y, y ∈ Y t → ∀ j, row j ≠ t → y j = 0)
    (hx : ∀ t x, x ∈ X t → ∀ j, col j ≠ t → x j = 0)
    (hpair : ∀ a b (y x : Fin h → R),
      re ∘ lownerLambdaClassProject row y a ∈ Y a →
      re ∘ lownerLambdaClassProject col x b ∈ X b →
      (2 : WithTop ℤ) ≤ v (algebraMap R K
        (lownerLambdaClassProject row y a ⬝ᵥ (A *ᵥ lownerLambdaClassProject col x b)))) :
    ∃ (L Q : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h)),
      rows.card = ∑ t, Module.finrank k (Y t) ∧
      cols.card = (∑ t, Module.finrank k (X t)) ∧
      (L.map re).det ≠ 0 ∧ (Q.map re).det ≠ 0 ∧
      (∀ i ∈ rows, ∀ j, re ((L * A * Q) i j) = 0) ∧
      (∀ j ∈ cols, ∀ i, re ((L * A * Q) i j) = 0) ∧
      (∀ i ∈ rows, ∀ j ∈ cols, (2 : WithTop ℤ) ≤ v (algebraMap R K ((L * A * Q) i j))) := by
  have hcorner (y x : Fin h → R) (hy' : re ∘ y ∈ (lownerLambda_spaceSum Y).range)
      (hx' : re ∘ x ∈ (lownerLambda_spaceSum X).range) :
      (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (A *ᵥ x))) := by
    let lhs := fun a => lownerLambdaClassProject row y a
    let rhs := fun b => lownerLambdaClassProject col x b
    have he : y ⬝ᵥ (A *ᵥ x) = ∑ a, ∑ b, lhs a ⬝ᵥ (A *ᵥ rhs b) := by
      calc
        _ = (∑ a, lhs a) ⬝ᵥ (A *ᵥ (∑ b, rhs b)) := by
          rw [lownerLambdaClassProject_sum, lownerLambdaClassProject_sum]
        _ = _ := by
          simp only [sum_dotProduct, Matrix.mulVec_sum, dotProduct_sum]
          rw [Finset.sum_comm]
    rw [he, map_sum]
    apply AddValuation.map_le_sum
    intro a _
    rw [map_sum]
    apply AddValuation.map_le_sum
    intro b _
    apply hpair
    · rw [lownerLambda_residue_project]
      exact lownerLambda_local_from_sum row Y hy hy' a
    · rw [lownerLambda_residue_project]
      exact lownerLambda_local_from_sum col X hx hx' b
  obtain ⟨L, Q, rows, cols, hrows, hcols, hL, hQ, hleft, hright, htwo⟩ :=
    lownerLambda_selected_rectangle_basis A
      (lownerLambda_spaceSum Y).range (lownerLambda_spaceSum X).range
      (lownerLambda_spaceSum_le Y _ hY) (lownerLambda_spaceSum_le X _ hX) hcorner
  exact ⟨L, Q, rows, cols, hrows.trans (lownerLambda_spaceSum_finrank row Y hy),
    hcols.trans (lownerLambda_spaceSum_finrank col X hx), hL, hQ, hleft, hright, htwo⟩

end

end CatalanCore.Uniform.Content.Generic.UR
