module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ColumnOuter
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ColumnMatrix
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem outer_column_entry {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (a : ℂ) :
    outerSide C j false x 2 2*a*(outerSide C j true x 3 3)⁻¹ =
      Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x))*a := by
  simp [outerSide,mul_sub,Complex.exp_sub,div_eq_mul_inv]
  ring

theorem model_column (P : Parameters) (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P) (x : ℝ) :
    model P C j t o 4 x =
      (!![0,1,0,0; (gapPhase C j)⁻¹^2,0,0,0; 0,0,0,gapPhase C j*offsetColumn P o x;
        0,0,-gapPhase C j/offsetColumn P o x,0] : Mat) := by
  ext r a
  fin_cases r <;> fin_cases a <;> simp [model,weights,Ends.sheet,Equiv.swap_apply_def]

theorem column_band_jump_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ)
    (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 4) :
    jump C D j t k o 4 x = model P C j t o 4 x := by
  have h0 : 0 < x := lt_trans C.order.2.2.2.1 hx.1
  have h1 : x < 1 := lt_trans hx.2 C.order.2.2.2.2.2.1
  have hz : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h0
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast ne_of_lt h1
  have hone : 1-(x : ℂ) ≠ 0 := sub_ne_zero.mpr hz1.symm
  have ha : columnProduct (Beta.tuple P j o) x ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ hone)
  have hb := Weights.offsetColumn_ne_zero P o hz hz1
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  obtain ⟨h01,h10⟩ := outer_free_entries C j 4 (Or.inr (Or.inl rfl)) hx
  have hprod := column_band_outer_product C j hx
  have h23 : d 2*columnProduct (Beta.tuple P j o) x*(e 3)⁻¹ = gapPhase C j*offsetColumn P o x := by
    dsimp only [d,e]
    rw [outer_column_entry,physical_column_band hP C j o hx]
  have hh := columnSwap_sandwich d e (outerSide_entry_ne_zero C j true x)
    (columnProduct (Beta.tuple P j o) x) (gapPhase C j) (offsetColumn P o x) ha hκ hb h01 h10 h23 hprod
  rw [hd,he] at hh
  have hc : (lensSide P D j t k o 4 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
      lensSide P D j t k o 4 true x = columnSwap (columnProduct (Beta.tuple P j o) x) :=
    column_band_core C D hD j t k o hx ha
  calc
    jump C D j t k o 4 x = outerSide C j false x *
      ((lensSide P D j t k o 4 false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x * lensSide P D j t k o 4 true x) *
      (outerSide C j true x)⁻¹ := by simp only [jump,Matrix.mul_assoc]
    _ = _ := by rw [hc,hh,model_column P C j t o x]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

