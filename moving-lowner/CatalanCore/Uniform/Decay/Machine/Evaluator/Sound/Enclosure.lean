module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Chain
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Ends

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral
open MeasureTheory Set

 theorem enclosure_proof {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {x : Fin n → ℝ} {y : ℝ → ℂ} {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2)
    {c I₀ I₁ : ℂ} {ρ E₀ E₁ : ℝ} (hs : A.StartOK lo hi c ρ)
    (h₁ : A.Chain lo hi (1 / 2) c ρ (1 - η) I₁ E₁)
    (h₀ : A.Chain lo hi (1 / 2) c ρ η I₀ E₀) (hx : InBox lo hi x)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) :
    |(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re - (I₁ - I₀).re| ≤
      E₁ + E₀ + 4 * A.C * η ^ (1 - (A.s : ℝ)) / (1 - A.s) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have he0 := chain_sound_proof h₀ hh hx hy (hs x hx y hy)
  have he1 := chain_sound_proof h₁ hh hx hy (hs x hx y hy)
  have hleft : η ∈ Ioo (0 : ℝ) 1 := ⟨hη, by linarith⟩
  have hright : 1 - η ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
  have hi0 : IntervalIntegrable (A.integrand x y) volume (1 / 2) η :=
    ((integrand_continuousOn hy).mono (piece_interval_subset hh hleft)).intervalIntegrable
  have hi1 : IntervalIntegrable (A.integrand x y) volume (1 / 2) (1 - η) :=
    ((integrand_continuousOn hy).mono (piece_interval_subset hh hright)).intervalIntegrable
  have hemid : ‖(∫ t in η..(1 - η), A.integrand x y t) - (I₁ - I₀)‖ ≤ E₁ + E₀ := by
    rw [← intervalIntegral.integral_interval_sub_left hi1 hi0]
    calc
      _ = ‖((∫ t in (1 / 2 : ℝ)..(1 - η), A.integrand x y t) - I₁) -
          ((∫ t in (1 / 2 : ℝ)..η, A.integrand x y t) - I₀)‖ := by congr 1; abel
      _ ≤ ‖(∫ t in (1 / 2 : ℝ)..(1 - η), A.integrand x y t) - I₁‖ +
          ‖(∫ t in (1 / 2 : ℝ)..η, A.integrand x y t) - I₀‖ := norm_sub_le _ _
      _ ≤ E₁ + E₀ := add_le_add he1 he0
  have hend := norm_ends_proof hη hη'.le hy hb
  have hsum := (norm_sub_le_norm_sub_add_norm_sub
    (∫ t in Ioo (0 : ℝ) 1, A.integrand x y t)
    (∫ t in η..(1 - η), A.integrand x y t) (I₁ - I₀)).trans (add_le_add hend hemid)
  have hre := Complex.abs_re_le_norm
    ((∫ t in Ioo (0 : ℝ) 1, A.integrand x y t) - (I₁ - I₀))
  simp only [Complex.sub_re] at hre
  simpa only [Complex.sub_re, add_comm, add_left_comm, add_assoc] using hre.trans hsum

end CatalanCore.Uniform.Decay.Machine.CurveIntegral

