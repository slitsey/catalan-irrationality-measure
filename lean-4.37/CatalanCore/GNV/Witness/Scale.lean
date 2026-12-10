module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace CatalanCore.GNV.Witness

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Scaling the variable by a unit: `F(u X)`. -/
noncomputable def scaleX (u : ZMod ℓ) (F : (ZMod ℓ)[X]) : (ZMod ℓ)[X] := F.comp (C u * X)

theorem scaleX_prod (u : ZMod ℓ) {ι : Type*} (s : Finset ι) (F : ι → (ZMod ℓ)[X]) :
    scaleX u (∏ i ∈ s, F i) = ∏ i ∈ s, scaleX u (F i) := by
  unfold scaleX
  exact map_prod (compRingHom (C u * X : (ZMod ℓ)[X])) F s

theorem scaleX_derivative (u : ZMod ℓ) (F : (ZMod ℓ)[X]) :
    (scaleX u F).derivative = C u * scaleX u F.derivative := by
  unfold scaleX
  rw [derivative_comp, derivative_C_mul_X]

/-- The squarefree Bézout identity survives scaling the variable by a nonzero scalar. -/
theorem bezout_deriv_scale {u : ZMod ℓ} (hu : u ≠ 0) {F : (ZMod ℓ)[X]}
    (h : ∃ a b : (ZMod ℓ)[X], a * F + b * F.derivative = 1) :
    ∃ a b : (ZMod ℓ)[X], a * scaleX u F + b * (scaleX u F).derivative = 1 := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨scaleX u a, C u⁻¹ * scaleX u b, ?_⟩
  have h2 := congrArg (scaleX u) h
  have h1 : scaleX u (1 : (ZMod ℓ)[X]) = 1 := by simp [scaleX]
  have hadd : ∀ x y : (ZMod ℓ)[X], scaleX u (x + y) = scaleX u x + scaleX u y := by
    intro x y; simp [scaleX]
  have hmul : ∀ x y : (ZMod ℓ)[X], scaleX u (x * y) = scaleX u x * scaleX u y := by
    intro x y; simp [scaleX]
  rw [hadd, hmul, hmul, h1] at h2
  rw [scaleX_derivative]
  calc scaleX u a * scaleX u F + C u⁻¹ * scaleX u b * (C u * scaleX u F.derivative)
      = scaleX u a * scaleX u F + scaleX u b * scaleX u F.derivative * (C u⁻¹ * C u) := by ring
    _ = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hu, C_1, mul_one]; exact h2

/-- The root-freeness Bézout identity (against `X^ℓ - X`) survives the same scaling. -/
theorem bezout_frob_scale {u : ZMod ℓ} {F : (ZMod ℓ)[X]}
    (h : ∃ c d : (ZMod ℓ)[X], c * F + d * (X ^ ℓ - X) = 1) :
    ∃ c d : (ZMod ℓ)[X], c * scaleX u F + d * (X ^ ℓ - X) = 1 := by
  obtain ⟨c, d, h⟩ := h
  refine ⟨scaleX u c, scaleX u d * C u, ?_⟩
  have h2 := congrArg (scaleX u) h
  have h1 : scaleX u (1 : (ZMod ℓ)[X]) = 1 := by simp [scaleX]
  have hadd : ∀ x y : (ZMod ℓ)[X], scaleX u (x + y) = scaleX u x + scaleX u y := by
    intro x y; simp [scaleX]
  have hmul : ∀ x y : (ZMod ℓ)[X], scaleX u (x * y) = scaleX u x * scaleX u y := by
    intro x y; simp [scaleX]
  have hfr : scaleX u (X ^ ℓ - X : (ZMod ℓ)[X]) = C u * (X ^ ℓ - X) := by
    have : u ^ ℓ = u := ZMod.pow_card u
    simp only [scaleX, sub_comp, X_pow_comp, X_comp, mul_pow, ← C_pow, this]
    ring
  rw [hadd, hmul, hmul, h1, hfr] at h2
  calc scaleX u c * scaleX u F + scaleX u d * C u * (X ^ ℓ - X)
      = scaleX u c * scaleX u F + scaleX u d * (C u * (X ^ ℓ - X)) := by ring
    _ = 1 := h2

end CatalanCore.GNV.Witness
