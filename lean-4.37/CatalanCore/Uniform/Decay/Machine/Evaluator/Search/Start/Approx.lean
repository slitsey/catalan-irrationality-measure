module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Grid

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

 theorem candidates_near (y₀ : Gaussian) (M : ℕ) (hM : 0 < M) (w : ℂ)
    (hw : ‖w - toC y₀‖ ≤ (M : ℝ)) :
    ∃ c ∈ candidates y₀ M, ‖w - toC c‖ ≤ (2 : ℝ) / M := by
  have hN : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨i, hi, j, hj, hclose⟩ := grid_cover y₀ (2 * M ^ 2) (M : ℚ) hN (by exact_mod_cast hM) w (by exact_mod_cast hw)
  let c := add y₀ (((i : ℚ) - M ^ 2) / M, ((j : ℚ) - M ^ 2) / M)
  have he : node y₀ (2 * M ^ 2) (M : ℚ) i j = c := by
    dsimp [node, c]
    congr 1
    apply Prod.ext <;> dsimp
    all_goals
      push_cast
      field_simp
      ring
  refine ⟨c, ?_, ?_⟩
  · unfold candidates
    apply List.mem_flatMap.mpr
    refine ⟨(i : ℕ), hi, ?_⟩
    apply List.mem_map.mpr
    exact ⟨(j : ℕ), hj, rfl⟩
  · rw [he] at hclose
    have hfrac : ((4 * (M : ℚ) / (2 * M ^ 2 : ℕ) : ℚ) : ℝ) = (2 : ℝ) / M := by
      push_cast
      field_simp
      ring
    rwa [hfrac] at hclose

 theorem radius_near (M : ℕ) (hM : 0 < M) (R : ℝ) (hR : 0 ≤ R) (hRM : R ≤ M) :
    ∃ k ∈ List.range (3 * M ^ 2 + 1), ((k : ℚ) / M : ℝ) ≤ R ∧
      R < ((k : ℚ) / M : ℝ) + 1 / (M : ℝ) := by
  let k : ℕ := ⌊R * M⌋₊
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hk0 : (k : ℝ) ≤ R * M := Nat.floor_le (mul_nonneg hR hMr.le)
  have hk1 : R * M < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkn : k ≤ 3 * M ^ 2 := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith
  refine ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hkn), ?_, ?_⟩
  · push_cast
    exact (div_le_iff₀ hMr).mpr hk0
  · push_cast
    apply (lt_div_iff₀ hMr).mpr (by linarith : R * M < (k : ℝ) + 1) |>.trans_eq ?_
    rw [add_div, one_div]

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
