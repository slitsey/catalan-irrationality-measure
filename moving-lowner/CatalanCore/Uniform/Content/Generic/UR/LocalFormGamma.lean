module

public import CatalanCore.Uniform.Content.Generic.TheoremD.Class
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The class forms of a Gamma summand (S4, via Theorem D's class weights)

A Gamma endpoint of the point form is a summand `w(k) = z^k ∏ (a_j)_k/(b_j)_k` (`TheoremD.Datum`).  Its
form is summation, `g ↦ Σ_{k<N} w(k) g(k)`.  Splitting the summation index by its residue class
`k = k₀ + p y`, `k₀ < p` (the p-classes of the integer points), gives the class forms
`gammaClassForm D k₀ Y : g ↦ Σ_{y<Y} w1(y) · W_{k₀}(y) · g(k₀ + p y)` with the level-one weight `w1` and the
class weight `W_{k₀}`; by `TheoremD.classWeight_eq` this is exactly the original class sum
(`gammaClassForm_eq`), and the full form is the sum of the class forms (`gammaForm_eq_sum_classes`).
Nothing is assumed about the existence of a level-one functional: the forms are concrete finite sums.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open CatalanCore.Uniform.Content.Generic.TheoremD

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The form of a Gamma summand: `g ↦ Σ_{k<N} w(k) g(k)`. -/
def gammaForm (D : Datum p) (N : ℕ) : Polynomial ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] :=
  ∑ k ∈ range N, D.w k • Polynomial.leval ((k : ℕ) : ℚ_[p])

/-- The class form of the residue class `k₀` of a Gamma summand over the range `y < Y`:
`g ↦ Σ_y w1(y) W_{k₀}(y) g(k₀ + p y)`. -/
def gammaClassForm (D : Datum p) (k₀ Y : ℕ) : Polynomial ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] :=
  ∑ y ∈ range Y, (D.w1 y * D.W k₀ y) • Polynomial.leval (((k₀ + p * y : ℕ) : ℕ) : ℚ_[p])

/-- **The class form is the original class sum** (Theorem D(1), `classWeight_eq`). -/
theorem gammaClassForm_eq (D : Datum p) {k₀ : ℕ} (hk : k₀ < p) (Y : ℕ) :
    gammaClassForm D k₀ Y = ∑ y ∈ range Y, D.w (k₀ + p * y) • Polynomial.leval
      (((k₀ + p * y : ℕ) : ℕ) : ℚ_[p]) := by
  unfold gammaClassForm
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [classWeight_eq D hk y]

/-- The summation range `k < p Y` splits into the residue classes `k₀ < p`. -/
theorem gammaForm_eq_sum_classes (D : Datum p) (Y : ℕ) :
    gammaForm D (p * Y) = ∑ k₀ ∈ range p, gammaClassForm D k₀ Y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold gammaForm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : ℕ => k % p) (t := range p)
    (f := fun k : ℕ => D.w k • Polynomial.leval ((k : ℕ) : ℚ_[p]))
    (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))]
  refine Finset.sum_congr rfl fun k₀ hk₀ => ?_
  have hk : k₀ < p := Finset.mem_range.mp hk₀
  rw [gammaClassForm_eq D hk]
  have himg : (range (p * Y)).filter (fun k => k % p = k₀) =
      (range Y).image (fun y => k₀ + p * y) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨k / p, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hp]; linarith [mul_comm p Y]
      · have := Nat.mod_add_div k p
        omega
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · calc k₀ + p * y < p + p * y := by omega
          _ = p * (y + 1) := by ring
          _ ≤ p * Y := Nat.mul_le_mul_left _ hy
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  rw [himg, Finset.sum_image (fun y _ y' _ h => by
    have : p * y = p * y' := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this)]

end

end CatalanCore.Uniform.Content.Generic.UR
