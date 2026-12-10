module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreePair
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiagonalPhases
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem gauge_ratio (A B f c : ℂ) (hf : f ≠ 0) : (A*f)*c*(B*f)⁻¹ = A*c*B⁻¹ := by
  rw [_root_.mul_inv_rev]
  calc
    _ = A*c*B⁻¹*(f*f⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hf,mul_one]

theorem outer_diagonal_ratio {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (a : Fin 4) :
    outerSide C j false x a a*(outerSide C j true x a a)⁻¹ =
      Complex.exp ((P.n0*j : ℝ)*(star (C.g a x)-C.g a x)) := by
  have hf : (![1,freePhase C j,1,1] : Fin 4 → ℂ) a ≠ 0 := by
    fin_cases a <;> simp [freePhase,Complex.exp_ne_zero]
  simp only [outerSide,Matrix.diagonal_apply_eq,Bool.false_eq_true,ite_false,ite_true]
  have hh := gauge_ratio (Complex.exp ((P.n0*j : ℝ)*star (C.g a x)))
    (Complex.exp ((P.n0*j : ℝ)*C.g a x)) ((![1,freePhase C j,1,1] : Fin 4 → ℂ) a) 1 hf
  simp only [mul_one] at hh
  rw [hh,mul_sub,Complex.exp_sub,div_eq_mul_inv]

theorem outer_free_entries {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 3 ∨ I = 4 ∨ I = 5) {x : ℝ} (hx : x ∈ C.interval I) :
    outerSide C j false x 0 0*(outerSide C j true x 1 1)⁻¹ = 1 ∧
    outerSide C j false x 1 1*(outerSide C j true x 0 0)⁻¹ = (gapPhase C j)⁻¹^2 := by
  obtain ⟨h01,h10⟩ := free_pair_exponent C j I hI hx
  have hf : freePhase C j ≠ 0 := Complex.exp_ne_zero _
  have he01 : Complex.exp ((P.n0*j : ℝ)*star (C.g 0 x))*(Complex.exp ((P.n0*j : ℝ)*C.g 1 x))⁻¹ = freePhase C j := by
    simpa only [mul_sub,Complex.exp_sub,div_eq_mul_inv] using h01
  have he10 : Complex.exp ((P.n0*j : ℝ)*star (C.g 1 x))*(Complex.exp ((P.n0*j : ℝ)*C.g 0 x))⁻¹ = freePhase C j := by
    simpa only [mul_sub,Complex.exp_sub,div_eq_mul_inv] using h10
  constructor
  · simp only [outerSide,Matrix.diagonal_apply_eq,Bool.false_eq_true,ite_false,ite_true]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,_root_.mul_inv_rev]
    calc
      _ = (Complex.exp ((P.n0*j : ℝ)*star (C.g 0 x))*(Complex.exp ((P.n0*j : ℝ)*C.g 1 x))⁻¹)*(freePhase C j)⁻¹ := by ring
      _ = 1 := by rw [he01,mul_inv_cancel₀ hf]
  · simp only [outerSide,Matrix.diagonal_apply_eq,Bool.false_eq_true,ite_false,ite_true]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one]
    calc
      _ = (Complex.exp ((P.n0*j : ℝ)*star (C.g 1 x))*(Complex.exp ((P.n0*j : ℝ)*C.g 0 x))⁻¹)*freePhase C j := by ring
      _ = _ := by rw [he10,freePhase_eq_gapPhase_inv]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

