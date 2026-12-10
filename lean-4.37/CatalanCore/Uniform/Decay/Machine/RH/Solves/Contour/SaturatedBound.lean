module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorError
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
@[expose] public section
set_option autoImplicit false
open Filter Topology Matrix Complex Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem saturated_error {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {x : ℝ} (hx : x ∈ C.interval 2) :
    jump C D j t k o 2 x-model P C j t o 2 x =
      single 0 1 (outerSide C j false x 0 0*(outerSide C j true x 1 1)⁻¹) := by
  have hc := saturated_core C D hD j t k o hx
  change _ = diagonal (saturatedDiagonal P j o x)+single 0 1 1 at hc
  have hh : jump C D j t k o 2 x = outerSide C j false x *
      ((lensSide P D j t k o 2 false x)⁻¹*Beta.jump (Beta.tuple P j o) t k x x*lensSide P D j t k o 2 true x)*
      (outerSide C j true x)⁻¹ := by simp only [jump,Matrix.mul_assoc]
  rw [hh,hc,Matrix.mul_add,Matrix.add_mul,saturated_diagonal_normalization hP C j t o hx,outer_single_entry]
  simp only [mul_one]
  abel

theorem saturated_entry_norm {P : Parameters} (C : Curve P) (j : ℕ) {x : ℝ} (hx : x ∈ C.interval 2) :
    ‖outerSide C j false x 0 0*(outerSide C j true x 1 1)⁻¹‖ = Real.exp (-(P.n0*j : ℝ)*C.lensPhase x) := by
  have hc : outerSide C j false x 0 0*(outerSide C j true x 1 1)⁻¹ =
      Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 1 x))*(freePhase C j)⁻¹ := by
    simp [outerSide,mul_sub,Complex.exp_sub,div_eq_mul_inv]
    ring
  rw [hc,norm_mul,norm_inv,freePhase_norm,inv_one,mul_one,Complex.norm_exp]
  have hslit : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,by linarith [hx.2,C.order.2.2.1]⟩
  rw [C.lensPhase_eq_real_diff hslit]
  congr 1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.star_def,Complex.conj_re,mul_zero,sub_zero]
  ring

theorem saturated_bound {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval 2) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o 2 x-model P C j t o 2 x‖ ≤ A*Real.exp (-c*j) := by
  have hslit : K ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    have hh := hKI hx
    exact ⟨hh.1.le,by linarith [hh.2,C.order.2.2.1]⟩
  have hcont : ContinuousOn (fun x : ℝ => -C.lensPhase x) K := (C.continuousOn_real_lensPhase.mono hslit).neg
  have hneg : ∀ x ∈ K, -C.lensPhase x < 0 := by
    intro x hx
    exact neg_neg_of_pos ((C.real_signs hP).2.2.2.2.2 x ⟨(hKI hx).1.le,(hKI hx).2⟩)
  obtain ⟨d,hd,hmargin⟩ := uniform_negative hK hcont hneg
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  refine ⟨P.n0*d,mul_pos hn hd,4,by norm_num,?_⟩
  intro j t k o x hx
  rw [saturated_error hP C D hD j t k o (hKI hx)]
  calc
    _ ≤ 4*‖outerSide C j false x 0 0*(outerSide C j true x 1 1)⁻¹‖ := norm_single_le _ _ _
    _ = 4*Real.exp (-(P.n0*j : ℝ)*C.lensPhase x) := by rw [saturated_entry_norm C j (hKI hx)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left (hmargin x hx) (show (0 : ℝ) ≤ P.n0*j by positivity)
      convert hm using 1 <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

