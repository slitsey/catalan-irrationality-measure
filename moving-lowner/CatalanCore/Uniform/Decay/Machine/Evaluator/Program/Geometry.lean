module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open Set

theorem grid_bounds {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2)
    {H j : ℕ} (hH : 1 ≤ H) (hj : j ≤ H) :
    (η ≤ 1 / 2 + j * ((1 / 2 - η) / H) ∧ 1 / 2 + j * ((1 / 2 - η) / H) ≤ 1 - η) ∧
    (η ≤ 1 / 2 + j * (-(1 / 2 - η) / H) ∧ 1 / 2 + j * (-(1 / 2 - η) / H) ≤ 1 - η) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hq0 : (0 : ℝ) ≤ (j : ℝ) / H := by positivity
  have hq1 : (j : ℝ) / H ≤ 1 := (div_le_one hH').mpr (by exact_mod_cast hj)
  have hm0 := mul_nonneg hq0 (show 0 ≤ 1 / 2 - η by linarith)
  have hm1 := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ 1 / 2 - η by linarith)
  constructor <;> constructor <;> nlinarith [show (j : ℝ) * ((1 / 2 - η) / H) = ((j : ℝ) / H) * (1 / 2 - η) by ring,
    show (j : ℝ) * (-(1 / 2 - η) / H) = -(((j : ℝ) / H) * (1 / 2 - η)) by ring]

theorem grid_ends (η : ℚ) {H : ℕ} (hH : 1 ≤ H) :
    (1 / 2 : ℚ) + H * ((1 / 2 - η) / H) = 1 - η ∧
    (1 / 2 : ℚ) + H * (-(1 / 2 - η) / H) = η := by
  have hn : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  constructor <;> field_simp <;> ring

theorem mesh_size (η : ℚ) {H : ℕ} (hH : 1 ≤ H) (hη : (η : ℝ) < 1 / 2) :
    (H : ℝ) * |(((1 / 2 - η) / H : ℚ) : ℝ)| = 1 / 2 - η ∧
    (H : ℝ) * |((-(1 / 2 - η) / H : ℚ) : ℝ)| = 1 / 2 - η := by
  have hn : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hc₁ : (((1 / 2 - η) / H : ℚ) : ℝ) = (1 / 2 - (η : ℝ)) / H := by push_cast; rfl
  have hc₀ : ((-(1 / 2 - η) / H : ℚ) : ℝ) = -((1 / 2 - (η : ℝ)) / H) := by push_cast; ring
  rw [hc₁, hc₀, abs_neg, abs_of_pos (div_pos (by linarith) hn)]
  constructor <;> field_simp

theorem choose_mesh {η h : ℝ} (hη : η < 1 / 2) (hh : 0 < h) :
    ∃ H : ℕ, 1 ≤ H ∧ (1 / 2 - η) / H ≤ h := by
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 ((1 / 2 - η) / h))
  have hH1 : (1 : ℝ) < H := lt_of_le_of_lt (le_max_left _ _) hH
  have hH' : 1 ≤ H := by exact_mod_cast hH1.le
  refine ⟨H, hH', ?_⟩
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < H)).mpr
  have hd := lt_of_le_of_lt (le_max_right 1 ((1 / 2 - η) / h)) hH
  have := (div_lt_iff₀ hh).mp hd
  nlinarith

end CatalanCore.Uniform.Decay.Machine.ProgramAux
