module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! SH-P's exact cancellation of the integer-period part of balanced
floor profiles. The support and window conditions are separate. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- A weighted floor of the affine expression in the window position
and the scale. The normaliser floors have site coefficient zero. -/
structure IRShellFloor where
  site : ℤ
  direction : ℤ
  offset : ℤ
  weight : ℤ

def irShellFloorSum {ι : Type*} (s : Finset ι) (f : ι → IRShellFloor) (p n x : ℤ) : ℤ :=
  ∑ j ∈ s, (f j).weight * (((f j).site * x + (f j).direction * n + (f j).offset) / p)

/-- Shifting the scale by N full prime periods changes the floor profile
by N times its signed direction sum. -/
theorem ir_shell_floor_shift {ι : Type*} (s : Finset ι) (f : ι → IRShellFloor)
    {p : ℤ} (hp : p ≠ 0) (n N x : ℤ) :
    irShellFloorSum s f p (n + N * p) x =
      irShellFloorSum s f p n x + N * ∑ j ∈ s, (f j).weight * (f j).direction := by
  unfold irShellFloorSum
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : (f j).site * x + (f j).direction * (n + N * p) + (f j).offset =
      ((f j).site * x + (f j).direction * n + (f j).offset) + ((f j).direction * N) * p := by
    ring
  rw [h, Int.add_mul_ediv_right _ _ hp]
  ring

/-- The valuation profile with vanishing signed direction sum depends on
the scale only modulo the prime, the floor identity used in SH-P. -/
theorem ir_shell_floor_period {ι : Type*} (s : Finset ι) (f : ι → IRShellFloor)
    {p : ℤ} (hp : p ≠ 0) (n N x : ℤ)
    (h : ∑ j ∈ s, (f j).weight * (f j).direction = 0) :
    irShellFloorSum s f p (n + N * p) x = irShellFloorSum s f p n x := by
  rw [ir_shell_floor_shift s f hp, h, mul_zero, add_zero]

end CatalanCore.Uniform.Content.Generic.UR
