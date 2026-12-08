module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Piece
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory Set

theorem numeric_enclosure {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) (hb : A.Bounded x y) {η E : ℝ} (hη : 0 < η) (hη' : η < 1 / 2)
    {I₀ I₁ : ℚ × ℚ}
    (h₁ : ‖(∫ t in (1 / 2 : ℝ)..(1 - η), A.integrand x y t) - toC I₁‖ ≤ E)
    (h₀ : ‖(∫ t in (1 / 2 : ℝ)..η, A.integrand x y t) - toC I₀‖ ≤ E) :
    |(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re - ((I₁.1 : ℝ) - I₀.1)| ≤
      2 * E + 4 * A.C * η ^ (1 - (A.s : ℝ)) / (1 - A.s) := by
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hleft : η ∈ Ioo (0 : ℝ) 1 := ⟨hη, by linarith⟩
  have hright : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hi₁ : IntervalIntegrable (A.integrand x y) volume (1 / 2) (1 - η) :=
    ((CurveIntegral.integrand_continuousOn hy).mono (CurveIntegral.piece_interval_subset hmid hright)).intervalIntegrable
  have hi₀ : IntervalIntegrable (A.integrand x y) volume (1 / 2) η :=
    ((CurveIntegral.integrand_continuousOn hy).mono (CurveIntegral.piece_interval_subset hmid hleft)).intervalIntegrable
  have hpair : ‖(∫ t in η..(1 - η), A.integrand x y t) - (toC I₁ - toC I₀)‖ ≤ 2 * E := by
    rw [← intervalIntegral.integral_interval_sub_left hi₁ hi₀]
    calc
      _ = ‖((∫ t in (1 / 2 : ℝ)..(1 - η), A.integrand x y t) - toC I₁) -
          ((∫ t in (1 / 2 : ℝ)..η, A.integrand x y t) - toC I₀)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have htail := CurveIntegral.norm_ends_le hη hη'.le hy hb
  have hfull : ‖(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t) - (toC I₁ - toC I₀)‖ ≤
      2 * E + 4 * A.C * η ^ (1 - (A.s : ℝ)) / (1 - A.s) := by
    calc
      _ = ‖((∫ t in Ioo (0 : ℝ) 1, A.integrand x y t) - ∫ t in η..(1 - η), A.integrand x y t) +
          ((∫ t in η..(1 - η), A.integrand x y t) - (toC I₁ - toC I₀))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hre := (Complex.abs_re_le_norm _).trans hfull
  simpa [toC] using hre

end CatalanCore.Uniform.Decay.Machine.ProgramAux
