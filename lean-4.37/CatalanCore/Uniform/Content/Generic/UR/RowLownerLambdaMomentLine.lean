module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRectangle

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

/-- A projective moment level. Its defining equation also allows a
vertical line, which a synthetic HOL token can carry. -/
structure LownerLambdaMomentLine (k : Type*) [Field k] where
  mass : k
  moment : k
  nonzero : mass ≠ 0 ∨ moment ≠ 0

def LownerLambdaMomentLine.Holds {k : Type*} [Field k] (L : LownerLambdaMomentLine k)
    (a b : k) : Prop :=
  L.mass * a + L.moment * b = 0

theorem lownerLambdaMomentLine_exists {k : Type*} [Field k] (a b : k) :
    ∃ L : LownerLambdaMomentLine k, L.Holds a b := by
  classical
  by_cases hz : a = 0 ∧ b = 0
  · exact ⟨⟨1, 0, Or.inl one_ne_zero⟩, by simp [LownerLambdaMomentLine.Holds, hz]⟩
  · refine ⟨⟨b, -a, ?_⟩, ?_⟩
    · by_contra! h
      exact hz ⟨neg_eq_zero.mp h.2, h.1⟩
    · unfold LownerLambdaMomentLine.Holds
      ring

/-- Two moments on one projective line have zero displacement numerator. -/
theorem lownerLambdaMomentLine_det {k : Type*} [Field k] (L : LownerLambdaMomentLine k)
    {a b c d : k} (h₁ : L.Holds a b) (h₂ : L.Holds c d) : a * d - b * c = 0 := by
  change L.mass * a + L.moment * b = 0 at h₁
  change L.mass * c + L.moment * d = 0 at h₂
  rcases L.nonzero with hn | hn
  · apply (mul_left_cancel₀ hn)
    rw [mul_zero]
    linear_combination d * h₁ - b * h₂
  · apply (mul_left_cancel₀ hn)
    rw [mul_zero]
    linear_combination a * h₂ - c * h₁

/-- Restricting a chosen kernel space to one moment equation loses at
most one dimension, independently of how large the true kernel is. -/
theorem lownerLambda_moment_line_codim {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (f : V →ₗ[k] k) :
    Module.finrank k V - 1 ≤ Module.finrank k f.ker := by
  have h := f.finrank_range_add_finrank_ker
  have hbound := Submodule.finrank_le f.range
  rw [Module.finrank_self] at hbound
  omega

/-- The cross-residue form is the moment determinant divided by the
residue difference. This identity also applies to a vertical level. -/
theorem lownerLambda_cross_moment_zero {k r c : Type*} [Field k] [Fintype r] [Fintype c]
    (L : LownerLambdaMomentLine k) (V : r → k) (W : c → k) (y : r → k) (x : c → k) (δ : k)
    (hy : L.Holds (∑ i, y i) (∑ i, V i * y i))
    (hx : L.Holds (∑ j, x j) (∑ j, W j * x j)) :
    (∑ i, ∑ j, δ⁻¹ * (W j - V i) * y i * x j) = 0 := by
  calc
    _ = ∑ i : r, ((δ⁻¹ * y i) * (∑ j, W j * x j) -
        (δ⁻¹ * (V i * y i)) * (∑ j, x j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ j : c, ((δ⁻¹ * y i) * (W j * x j) - (δ⁻¹ * (V i * y i)) * x j) := by
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = δ⁻¹ * ((∑ i, y i) * (∑ j, W j * x j) -
        (∑ i, V i * y i) * (∑ j, x j)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ = 0 := by rw [lownerLambdaMomentLine_det L hy hx, mul_zero]

end CatalanCore.Uniform.Content.Generic.UR
