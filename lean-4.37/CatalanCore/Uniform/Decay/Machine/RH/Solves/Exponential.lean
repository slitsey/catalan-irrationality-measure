module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology

/-- A fixed multiplicative constant costs an arbitrarily small exponential rate. -/
theorem eventually_const_mul_exp_le (A b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, A * Real.exp (b * j) ≤ Real.exp ((b + ε) * j) := by
  have ht : Tendsto (fun j : ℕ => ε * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have he := (Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop A
  filter_upwards [he] with j hj
  calc
    A * Real.exp (b * j) ≤ Real.exp (ε * j) * Real.exp (b * j) :=
      mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le
    _ = Real.exp ((b + ε) * j) := by rw [← Real.exp_add]; congr 1; ring

/-- A strict rate margin makes a fixed multiple uniformly contractive. -/
theorem eventually_exp_contraction (A r ρ : ℝ) (hr : r < ρ) :
    ∀ᶠ j : ℕ in atTop, A * Real.exp ((r - ρ) * j) < 1 := by
  have ht : Tendsto (fun j : ℕ => (ρ - r) * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hr)
  have hzero : Tendsto (fun j : ℕ => Real.exp ((r - ρ) * (j : ℝ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => Real.exp ((r - ρ) * (j : ℝ))) =
        (fun x : ℝ => Real.exp (-x)) ∘ (fun j : ℕ => (ρ - r) * (j : ℝ)) := by
      funext j
      dsimp
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hmul : Tendsto (fun j : ℕ => A * Real.exp ((r - ρ) * (j : ℝ))) atTop (𝓝 0) := by
    simpa using hzero.const_mul A
  have h := hmul.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  simpa using h

#print axioms eventually_const_mul_exp_le
#print axioms eventually_exp_contraction

end CatalanCore.Uniform.Decay.Machine.RH

