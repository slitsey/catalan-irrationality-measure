module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowBandLeft
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem normalized_row_factorization {P : Parameters} (C : Curve P) (j : ℕ) (t : ℂ)
    (right : Bool) (o : Offset P) {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) * rawRowWeight (Beta.tuple P j o) t right x =
      (-(Real.pi*Complex.I)*(if right then t/2 else 1)/Beta.sq x * offsetRow P o 0 x) *
      (Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) * rowProduct (Beta.nominal P j) x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  have hA : 1-1/(x : ℂ) ≠ 0 := by
    intro hh
    exact hx1 (inv_eq_one.mp (by simpa only [one_div] using (sub_eq_zero.mp hh).symm))
  rw [rawRowWeight_product,rowProduct_tuple P j o hx0 hA]
  ring

theorem physical_row_band_right {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (t : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 7) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) * rawRowWeight (Beta.tuple P j o) t true x =
      offsetRow P o 0 x * rightWeight t x := by
  have hx1 : 1 < x := lt_trans C.order.2.2.2.2.2.2.1 hx.1
  rw [normalized_row_factorization C j t true o (ne_of_gt (lt_trans zero_lt_one hx1)) (ne_of_gt hx1),
    nominal_row_band_right hP C j hx]
  simp only [ite_true,mul_one,rightWeight]
  ring

theorem physical_row_band_left {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (t : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 1) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) * rawRowWeight (Beta.tuple P j o) t false x =
      offsetRow P o 0 x * leftWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ x := by
  have hx0 : x < 0 := lt_trans hx.2 (by norm_num)
  have hx1 : x < 1 := lt_trans hx.2 (by norm_num)
  rw [normalized_row_factorization C j t false o (ne_of_lt hx0) (ne_of_lt hx1),
    nominal_row_band_left hP C j o hx]
  simp only [Bool.false_eq_true,ite_false,mul_one,leftWeight]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
