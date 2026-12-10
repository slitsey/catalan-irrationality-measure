module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Algebra
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def rowProduct (p : Beta.Tuple) (z : ℂ) : ℂ :=
  Beta.z₂ z ^ (-p.g) * (1-1/z) ^ p.h * z ^ (-p.C)
noncomputable def columnProduct (p : Beta.Tuple) (z : ℂ) : ℂ := z ^ p.b * (1-z) ^ p.q

theorem rowProduct_add (p q : Beta.Tuple) {z : ℂ} (hz : z ≠ 0) (h1 : 1-1/z ≠ 0) :
    rowProduct (StepsProof.addTuple p q) z = rowProduct p z * rowProduct q z := by
  simp only [rowProduct,StepsProof.addTuple,neg_add,zpow_add₀ hz,zpow_add₀ h1,zpow_add₀ (Beta.z₂_ne_zero z)]
  ring

theorem columnProduct_add (p q : Beta.Tuple) {z : ℂ} (hz : z ≠ 0) (h1 : 1-z ≠ 0) :
    columnProduct (StepsProof.addTuple p q) z = columnProduct p z * columnProduct q z := by
  simp only [columnProduct,StepsProof.addTuple,zpow_add₀ hz,zpow_add₀ h1]
  ring

theorem rowProduct_tuple (P : Parameters) (j : ℕ) (o : Offset P) {z : ℂ}
    (hz : z ≠ 0) (h1 : 1-1/z ≠ 0) :
    rowProduct (Beta.tuple P j o) z = rowProduct (Beta.nominal P j) z * offsetRow P o 0 z := by
  rw [StepsProof.tuple_add_offset,rowProduct_add _ _ hz h1]
  rfl

theorem columnProduct_tuple (P : Parameters) (j : ℕ) (o : Offset P) {z : ℂ}
    (hz : z ≠ 0) (h1 : 1-z ≠ 0) :
    columnProduct (Beta.tuple P j o) z = columnProduct (Beta.nominal P j) z * offsetColumn P o z := by
  rw [StepsProof.tuple_add_offset,columnProduct_add _ _ hz h1]
  rfl

theorem rowProduct_nominal (P : Parameters) (j : ℕ) (z : ℂ) :
    rowProduct (Beta.nominal P j) z = rowProduct (Beta.nominal P 1) z ^ j := by
  have hg : (Beta.nominal P j).g = (Beta.nominal P 1).g * (j : ℤ) := by simp [Beta.nominal,Parameters.g]
  have hh : (Beta.nominal P j).h = (Beta.nominal P 1).h * (j : ℤ) := by simp [Beta.nominal,Parameters.h]
  have hC : (Beta.nominal P j).C = (Beta.nominal P 1).C * (j : ℤ) := by
    simp [Beta.nominal,Parameters.C,Parameters.L,Parameters.n,Parameters.b,Parameters.q,Parameters.g]
    ring
  simp only [rowProduct,hg,hh,hC,← neg_mul,zpow_mul,zpow_natCast,mul_pow]

theorem columnProduct_nominal (P : Parameters) (j : ℕ) (z : ℂ) :
    columnProduct (Beta.nominal P j) z = columnProduct (Beta.nominal P 1) z ^ j := by
  have hb : (Beta.nominal P j).b = (Beta.nominal P 1).b * (j : ℤ) := by simp [Beta.nominal,Parameters.b]
  have hq : (Beta.nominal P j).q = (Beta.nominal P 1).q * (j : ℤ) := by simp [Beta.nominal,Parameters.q]
  simp only [columnProduct,hb,hq,zpow_mul,zpow_natCast,mul_pow]

theorem norm_zpow_exp {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    ‖z ^ k‖ = Real.exp ((k : ℝ) * Real.log ‖z‖) := by
  rw [norm_zpow,← Real.rpow_intCast,Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
