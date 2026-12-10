module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandMatrix
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandOuter
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PhysicalRows
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem outer_row_entry {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (a : ℂ) :
    outerSide C j false x 0 0*a*(outerSide C j true x 2 2)⁻¹ =
      Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x))*a := by
  simp [outerSide,mul_sub,Complex.exp_sub,div_eq_mul_inv]
  ring

theorem row_band_normalization {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 1 ∨ I = 7) {x : ℝ} (hx : x ∈ C.interval I) (a : ℂ) (ha : a ≠ 0) :
    outerSide C j false x * rowSwap a * (outerSide C j true x)⁻¹ =
      rowSwap (Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x))*a) := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  obtain ⟨h1,h3,h02⟩ := row_band_outer_relations C j I hI hx
  have hh := rowSwap_sandwich d e (outerSide_entry_ne_zero C j false x)
    (outerSide_entry_ne_zero C j true x) a ha h1 h3 h02
  rw [hd,he] at hh
  simpa only [d,e,outer_row_entry] using hh

theorem model_row_left (P : Parameters) (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P) (x : ℝ) :
    model P C j t o 1 x = rowSwap (offsetRow P o 0 x*leftWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ x) := by
  ext r a
  fin_cases r <;> fin_cases a <;> simp [model,weights,Ends.sheet,Equiv.swap_apply_def,rowSwap]

theorem model_row_right (P : Parameters) (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P) (x : ℝ) :
    model P C j t o 7 x = rowSwap (offsetRow P o 0 x*rightWeight t x) := by
  ext r a
  fin_cases r <;> fin_cases a <;> simp [model,weights,Ends.sheet,Equiv.swap_apply_def,rowSwap]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

