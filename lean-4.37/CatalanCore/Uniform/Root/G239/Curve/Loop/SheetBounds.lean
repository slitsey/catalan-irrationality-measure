module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Complex

theorem difference_norm_le {u₀ u₃ v₀ v₃ : ℂ} {e₀ e₃ : ℝ}
    (h₀ : ‖u₀-v₀‖ ≤ e₀) (h₃ : ‖u₃-v₃‖ ≤ e₃) :
    ‖(u₀-u₃)-(v₀-v₃)‖ ≤ e₀+e₃ := by
  rw [show (u₀-u₃)-(v₀-v₃) = (u₀-v₀)-(u₃-v₃) by ring]
  exact (norm_sub_le _ _).trans (add_le_add h₀ h₃)

theorem transformed_derivative_error {u₀ u₃ v₀ v₃ d : ℂ} {n e₀ e₃ T s a : ℝ}
    (hn : 0 ≤ n) (h₀ : ‖u₀-v₀‖ ≤ e₀) (h₃ : ‖u₃-v₃‖ ≤ e₃) (hd : ‖d‖ ≤ T) :
    |((n:ℂ)*((s-a:ℝ):ℂ)*((u₀-u₃)-(v₀-v₃))*d).re| ≤ n*(e₀+e₃)*T*|s-a| := by
  have he₀ : 0 ≤ e₀ := (norm_nonneg _).trans h₀
  have he₃ : 0 ≤ e₃ := (norm_nonneg _).trans h₃
  have hdiff := difference_norm_le h₀ h₃
  calc
    _ ≤ ‖(n:ℂ)*((s-a:ℝ):ℂ)*((u₀-u₃)-(v₀-v₃))*d‖ := Complex.abs_re_le_norm _
    _ = n*|s-a| *‖(u₀-u₃)-(v₀-v₃)‖*‖d‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    _ ≤ n*|s-a| *(e₀+e₃)*T := by
      gcongr
    _ = _ := by ring

theorem ordinary_derivative_error {y v₁ u₃ v₃ d : ℂ} {n e₁ e₃ T s a : ℝ}
    (hn : 0 ≤ n) (he₃ : 0 ≤ e₃) (hs : |s-a| ≤ 1)
    (h₁ : ‖y-v₁‖ ≤ e₁) (h₃ : ‖u₃-v₃‖ ≤ e₃) (hd : ‖d‖ ≤ T) :
    |((n:ℂ)*((y-v₁)-((s-a:ℝ):ℂ)*(u₃-v₃))*d).re| ≤ n*(e₁+e₃)*T := by
  have he₁ : 0 ≤ e₁ := (norm_nonneg _).trans h₁
  have hh : ‖(y-v₁)-((s-a:ℝ):ℂ)*(u₃-v₃)‖ ≤ e₁+e₃ := by
    calc
      _ ≤ ‖y-v₁‖+‖((s-a:ℝ):ℂ)*(u₃-v₃)‖ := norm_sub_le _ _
      _ = ‖y-v₁‖+|s-a| *‖u₃-v₃‖ := by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ e₁+1*e₃ := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ‖(n:ℂ)*((y-v₁)-((s-a:ℝ):ℂ)*(u₃-v₃))*d‖ := Complex.abs_re_le_norm _
    _ = n*‖(y-v₁)-((s-a:ℝ):ℂ)*(u₃-v₃)‖*‖d‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    _ ≤ _ := by gcongr

#print axioms transformed_derivative_error
#print axioms ordinary_derivative_error
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
