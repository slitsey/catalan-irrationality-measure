module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTerms

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- Pole membership for one rational increment at the given prime. -/
def lownerPoleAt (p i : ℕ) (s : ℚ) : Prop := (p : ℤ) ∣ (s.den : ℤ) * (i : ℤ) + s.num

instance (p i : ℕ) (s : ℚ) : Decidable (lownerPoleAt p i s) := by
  unfold lownerPoleAt
  infer_instance

/-- The rational lift of the first polar prefix digit in the simple range. -/
def lownerPolarPrefixQ (S : CauchyScheme) (p t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
    if lownerPoleAt p i a.1 then (p : ℚ) * (S.netCoeff a.1 a.2 / ((i : ℚ) + a.1)) else 0

/-- The bounded-increment portion of the simple prefix. -/
def lownerUnitPrefixQ (S : CauchyScheme) (p t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
    if lownerPoleAt p i a.1 then 0 else S.netCoeff a.1 a.2 / ((i : ℚ) + a.1)

/-- The rational lift of the first polar diagonal digit in the simple range. -/
def lownerPolarDiagQ (S : CauchyScheme) (p t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
    if lownerPoleAt p i a.1 then -(p : ℚ)^2 * (S.netCoeff a.1 a.2 / ((i : ℚ) + a.1)^2) else 0

/-- The unit increments in the derivative prefix. -/
def lownerUnitDiagQ (S : CauchyScheme) (p t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
    if lownerPoleAt p i a.1 then 0 else -(S.netCoeff a.1 a.2 / ((i : ℚ) + a.1)^2)

section

variable {K : Type*} [Field K] [CharZero K]

/-- Exact simple-prefix split on the compiled rational data. -/
theorem lownerPolarPrefixQ_split (S : CauchyScheme) (p t : ℕ)
    (hS : ∀ a ∈ lownerActiveTerms S, a.2 = 1) :
    (p : K) * (RatData.ofTerms S.terms).f t =
      (lownerPolarPrefixQ S p t : K) + (p : K) * (lownerUnitPrefixQ S p t : K) := by
  unfold RatData.f lownerPolarPrefixQ lownerUnitPrefixQ
  simp only [lownerGrouped_eval, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
  by_cases hp : lownerPoleAt p i a.1
  · simp [hp, hS a ha, div_eq_mul_inv]
  · simp [hp, hS a ha, div_eq_mul_inv]

/-- Exact derivative-prefix split. The free diagonal constant is added
by the frame after this split. -/
theorem lownerPolarDiagQ_split (S : CauchyScheme) (p t : ℕ)
    (hS : ∀ a ∈ lownerActiveTerms S, a.2 = 1) :
    (p : K)^2 * (RatData.ofTerms S.terms).dsum t =
      (lownerPolarDiagQ S p t : K) + (p : K)^2 * (lownerUnitDiagQ S p t : K) := by
  unfold RatData.dsum lownerPolarDiagQ lownerUnitDiagQ
  simp only [lownerGrouped_deriv, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
  by_cases hp : lownerPoleAt p i a.1
  · simp [hp, hS a ha, div_eq_mul_inv]
  · simp [hp, hS a ha, div_eq_mul_inv, mul_neg]

end
end CatalanCore.Uniform.Content.Generic.UR
