module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedPhases
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SlitOffset
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OuterRatios
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Matrix Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def saturatedDiagonal (P : Parameters) (j : ℕ) (o : Offset P) (x : ℝ) : Fin 4 → ℂ :=
  ![Beta.z₂ x^(2*(Beta.tuple P j o).g),-(star (Beta.z₂ (x : ℂ)))^(2*(Beta.tuple P j o).g),1,1]

theorem saturated_weight_phase {P : Parameters} (hP : Admissible P) (C : Curve P) (j : ℕ) (t : ℂ)
    (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 2) (a : Fin 4) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g a x)-C.g a x))*saturatedDiagonal P j o x a =
      weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t 2 a x := by
  have hx0 : x < 0 := lt_trans hx.2 C.order.2.2.1
  have hx1 : x < 1 := lt_trans hx0 zero_lt_one
  have hn0 : x ≠ 0 := ne_of_lt hx0
  have hn1 : x ≠ 1 := ne_of_lt hx1
  have hslit : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,hx1.le⟩
  have hratio := offset_row_ratio P o hn0 hn1
  have hq : star (Beta.z₂ (x : ℂ)) = (Beta.z₂ x)⁻¹ := eq_inv_of_mul_eq_one_left (preimage_star_mul hslit)
  have hinv : offsetRow P o 0 x/offsetRow P o 1 x = (Beta.z₂ x^(2*(offset P o).g))⁻¹ := by
    rw [← hratio,inv_div]
  have hw0 : weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t 2 0 x =
      (gapPhase C j)⁻¹^2*Beta.z₂ x^(2*(offset P o).g) := by
    change (gapPhase C j)⁻¹^2*intervalOffsetRow P o 2 1 x/intervalOffsetRow P o 2 0 x = _
    rw [intervalOffsetRow_two_eq P o hx1 0,intervalOffsetRow_two_eq P o hx1 1,mul_div_assoc,hratio]
  have hw1 : weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t 2 1 x =
      -(star (Beta.z₂ (x : ℂ)))^(2*(offset P o).g) := by
    change -intervalOffsetRow P o 2 0 x/intervalOffsetRow P o 2 1 x = _
    rw [intervalOffsetRow_two_eq P o hx1 0,intervalOffsetRow_two_eq P o hx1 1,neg_div,
      hinv,hq,_root_.inv_zpow]
  obtain ⟨hp0,hp1⟩ := saturated_tuple_phases hP C j o hx
  fin_cases a
  · change Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 0 x))*Beta.z₂ x^(2*(Beta.tuple P j o).g) = weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t 2 0 x
    rw [hw0]
    exact hp0
  · change Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 1 x))*(-(star (Beta.z₂ (x : ℂ)))^(2*(Beta.tuple P j o).g)) = weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t 2 1 x
    rw [hw1]
    simpa only [saturatedDiagonal,Matrix.cons_val_one,mul_neg] using congrArg Neg.neg hp1
  · simpa [saturatedDiagonal,weights] using second_diagonal_phase C j 2 (Or.inl rfl) hx
  · simpa [saturatedDiagonal,weights] using third_diagonal_phase C j 2 (by norm_num) hx

theorem saturated_diagonal_normalization {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (t : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 2) :
    outerSide C j false x * diagonal (saturatedDiagonal P j o x) * (outerSide C j true x)⁻¹ = model P C j t o 2 x := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  have hs : ∀ a : Fin 4, Ends.sheet 2 a = a := by simp [Ends.sheet]
  ext r a
  have hh := diagonal_sandwich d e (outerSide_entry_ne_zero C j true x) (diagonal (saturatedDiagonal P j o x)) r a
  rw [hd,he] at hh
  rw [hh]
  dsimp only [d,e]
  by_cases hr : r = a
  · subst r
    simp only [Matrix.diagonal_apply_eq,model,hs,ite_true]
    calc
      _ = (outerSide C j false x a a*(outerSide C j true x a a)⁻¹)*saturatedDiagonal P j o x a := by ring
      _ = _ := by rw [outer_diagonal_ratio,saturated_weight_phase hP C j t o hx]
  · simp [Matrix.diagonal_apply_ne _ hr,model,hs,hr]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

