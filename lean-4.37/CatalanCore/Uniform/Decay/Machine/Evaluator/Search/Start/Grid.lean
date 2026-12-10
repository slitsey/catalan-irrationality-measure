module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Program
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

private theorem grid_coordinate (a R : ℚ) (M : ℕ) (hM : 0 < M) (hR : 0 < R)
    (x : ℝ) (hx : |x - a| ≤ R) :
    ∃ i ≤ M, |x - ((a - R + 2 * R * i / M : ℚ) : ℝ)| ≤ ((2 * R / M : ℚ) : ℝ) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  let u : ℝ := (x - a + R) * M / (2 * R)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hMr.le) (by positivity)
  have huM : u ≤ M := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (R : ℝ))).mpr
    nlinarith
  let i : ℕ := ⌊u⌋₊
  have hi0 : (i : ℝ) ≤ u := Nat.floor_le hu0
  have hi1 : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
  refine ⟨i, Nat.floor_le_of_le huM, ?_⟩
  push_cast
  have he : x - ((a : ℝ) - R + 2 * R * i / M) =
      (2 * R / M) * (u - i) := by
    dsimp [u]
    field_simp
    ring
  rw [he, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hi0))]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

 theorem norm_le_l1 (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = _ := by simp [norm_mul]

 theorem grid_cover (y₀ : Gaussian) (M : ℕ) (R : ℚ) (hM : 0 < M) (hR : 0 < R)
    (w : ℂ) (hw : ‖w - toC y₀‖ ≤ R) :
    ∃ i ∈ List.range (M + 1), ∃ j ∈ List.range (M + 1),
      ‖w - toC (node y₀ M R i j)‖ ≤ ((4 * R / M : ℚ) : ℝ) := by
  have hre : |w.re - (y₀.1 : ℝ)| ≤ R := by
    simpa [toC] using (Complex.abs_re_le_norm (w - toC y₀)).trans hw
  have him : |w.im - (y₀.2 : ℝ)| ≤ R := by
    simpa [toC] using (Complex.abs_im_le_norm (w - toC y₀)).trans hw
  obtain ⟨i, hi, hxi⟩ := grid_coordinate y₀.1 R M hM hR w.re hre
  obtain ⟨j, hj, hxj⟩ := grid_coordinate y₀.2 R M hM hR w.im him
  refine ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
    j, List.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
  have hi' : |(w - toC (node y₀ M R i j)).re| ≤ ((2 * R / M : ℚ) : ℝ) := by
    simpa [node, add, toC, sub_eq_add_neg, add_assoc] using hxi
  have hj' : |(w - toC (node y₀ M R i j)).im| ≤ ((2 * R / M : ℚ) : ℝ) := by
    simpa [node, add, toC, sub_eq_add_neg, add_assoc] using hxj
  calc ‖w - toC (node y₀ M R i j)‖ ≤ _ := norm_le_l1 _
    _ ≤ ((2 * R / M : ℚ) : ℝ) + ((2 * R / M : ℚ) : ℝ) := add_le_add hi' hj'
    _ = _ := by push_cast; ring

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
