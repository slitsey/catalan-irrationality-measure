module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
open Seams

noncomputable def rowPrefactor (P : Parameters) (o : Offset P) (right : Bool) (t z : ℂ) : ℂ :=
  -(Real.pi*Complex.I)*(if right then t/2 else 1)/Beta.sq z*offsetRow P o 0 z

theorem raw_row_factorization (P : Parameters) (j : ℕ) (o : Offset P) (right : Bool) (t : ℂ)
    {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    rawRowWeight (Beta.tuple P j o) t right z = rowPrefactor P o right t z*rowProduct (Beta.nominal P j) z := by
  rw [rawRowWeight_product,rowProduct_tuple P j o hz (Weights.one_sub_inv_ne_zero hz hz1)]
  dsimp only [rowPrefactor]
  ring

theorem rowPrefactor_norm (P : Parameters) (o : Offset P) (right : Bool) (t z : ℂ) (ht : ‖t‖ = 1) :
    ‖(rowPrefactor P o right t z)⁻¹‖ = ‖(rowPrefactor P o right 1 z)⁻¹‖ := by
  cases right <;> simp [rowPrefactor,norm_inv,norm_mul,norm_div,ht]

theorem opening_row_norm {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hmeet : MeetAt (1/2) e (C.y 0) (C.y 2))
    (hbase : C.rowPhase e = 0) (j : ℕ) (o : Offset P) (right : Bool) (t : ℂ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp ((P.n0*j : ℝ)*(C.g 2 z-C.g 0 z))*(rawRowWeight (Beta.tuple P j o) t right z)⁻¹‖ =
      ‖(rowPrefactor P o right t z)⁻¹‖*Real.exp (-(P.n0*j : ℝ)*bandPhase C 0 2 e z) := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  rw [raw_row_factorization P j o right t hz0 hz1,_root_.mul_inv_rev]
  calc
    _ = ‖(rowPrefactor P o right t z)⁻¹‖ *
      ‖Complex.exp ((P.n0*j : ℝ)*(C.g 2 z-C.g 0 z))*(rowProduct (Beta.nominal P j) z)⁻¹‖ := by simp only [norm_mul]; ring
    _ = _ := by rw [opening_nominal_row_norm hP C e he0 he1 hmeet hbase j hz]

theorem opening_column_norm {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he : e ∈ Ioo (0 : ℝ) 1) (hmeet : MeetAt (1/2) e (C.y 2) (C.y 3))
    (hbase : C.colPhase e = 0) (j : ℕ) (o : Offset P) {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp ((P.n0*j : ℝ)*(C.g 3 z-C.g 2 z))*(columnProduct (Beta.tuple P j o) z)⁻¹‖ =
      ‖(offsetColumn P o z)⁻¹‖*Real.exp (-(P.n0*j : ℝ)*bandPhase C 2 3 e z) := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : 1-z ≠ 0 := by intro hh; have he := sub_eq_zero.mp hh; have hh := congrArg Complex.im he; simp at hh; linarith
  rw [columnProduct_tuple P j o hz0 hz1,_root_.mul_inv_rev]
  calc
    _ = ‖(offsetColumn P o z)⁻¹‖ *
      ‖Complex.exp ((P.n0*j : ℝ)*(C.g 3 z-C.g 2 z))*(columnProduct (Beta.nominal P j) z)⁻¹‖ := by simp only [norm_mul]; ring
    _ = _ := by rw [opening_nominal_column_norm hP C e he hmeet hbase j hz]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
