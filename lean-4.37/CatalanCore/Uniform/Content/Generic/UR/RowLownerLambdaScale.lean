module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! The input scale and all-extra geometry in HOL's Cauchy bulk reader. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Filter CatalanCore.Uniform.Content.Generic.HOL
open scoped Topology

theorem lownerLambda_cell_nonpos (g : FrameGeometry) (ha : g.a ≤ 0) (n : ℕ) :
    g.cell n = (⟨0,g.I⟩ : FrameGeometry).cell n := by
  have hm : ⌊g.a*(n : ℚ)⌋₊ = 0 :=
    Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg _))
  simp [FrameGeometry.cell,hm]

/-- For a ≥ 1 the same frame occurs at its actual number of extra nodes. -/
theorem lownerLambda_cell_all_extras (g : FrameGeometry) (ha : 1 ≤ g.a) (n : ℕ) :
    g.cell n = (⟨1,g.I⟩ : FrameGeometry).cell (g.cell n).2 := by
  let m := ⌊g.a*(n : ℚ)⌋₊
  have hn : n ≤ m := by
    apply Nat.le_floor
    have hm := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℚ) n)
    simpa only [one_mul] using hm
  change (n-m+g.I.toFinset.card,m) = (⟨1,g.I⟩ : FrameGeometry).cell m
  simp [FrameGeometry.cell,Nat.sub_eq_zero_of_le hn]

theorem lownerLambda_extra_ratio (g : FrameGeometry) (ha : 0 ≤ g.a) :
    Tendsto (fun n : ℕ => ((g.cell n).2 : ℝ)/(n : ℝ)) atTop (𝓝 (g.a : ℝ)) := by
  have hR : (0 : ℝ) ≤ (g.a : ℝ) := by exact_mod_cast ha
  have h := (tendsto_nat_floor_mul_div_atTop hR).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro n
  change (↑⌊(g.a : ℝ)*(n : ℝ)⌋₊ : ℝ)/(n : ℝ) = (↑⌊g.a*(n : ℚ)⌋₊ : ℝ)/(n : ℝ)
  have hc : ((g.a*(n : ℚ) : ℚ) : ℝ) = (g.a : ℝ)*(n : ℝ) := by
    simp
  rw [← hc]
  simp only [← Int.floor_toNat, Rat.floor_cast]

theorem lownerLambda_all_extras_atTop (g : FrameGeometry) (ha : 1 ≤ g.a) :
    Tendsto (fun n : ℕ => (g.cell n).2) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  apply Nat.le_floor
  have hm := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℚ) n)
  simpa only [one_mul] using hm

end CatalanCore.Uniform.Content.Generic.UR
