module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Phase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization
@[expose] public section
set_option autoImplicit false
open Complex Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem sq_analyticAt_nonreal {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ Beta.sq z := by
  have hm : z-1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz))
  have hp : z+1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz))
  exact ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hm).mul
    ((analyticAt_id.add analyticAt_const).cpow analyticAt_const hp)

theorem z₂_analyticAt_nonreal {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ Beta.z₂ z :=
  analyticAt_id.add (sq_analyticAt_nonreal hz)

theorem offsetRow_analyticAt_nonreal (P : Parameters) (o : Offset P) (a : Fin 2)
    {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (offsetRow P o a) z := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  have hs : AnalyticAt ℂ (fun z => if a = 0 then Beta.z₂ z else Beta.z₁ z) z ∧
      (if a = 0 then Beta.z₂ z else Beta.z₁ z) ≠ 0 := by
    constructor
    · by_cases ha : a = 0
      · simpa only [ha,ite_true] using z₂_analyticAt_nonreal hz
      · simpa only [ha,ite_false,Beta.z₁,Pi.sub_def,id_eq] using analyticAt_id.sub (sq_analyticAt_nonreal hz)
    · split_ifs
      · exact Beta.z₂_ne_zero _
      · exact Beta.z₁_ne_zero _
  unfold offsetRow
  simpa only [ite_apply] using
    (Weights.rowFactor_analytic_ne _ (offset P o).g (offset P o).h (offset P o).C hs hz0 hz1).1

theorem elementary_analyticAt (a b : Fin 4) {c : ℂ → ℂ} {z : ℂ} (hc : AnalyticAt ℂ c z) :
    AnalyticAt ℂ (fun w => (1 : Mat)+single a b (c w)) z := by
  have hs : AnalyticAt ℂ (fun w => c w • (single a b 1 : Mat)) z := hc.smul analyticAt_const
  simpa only [Matrix.smul_single,smul_eq_mul,mul_one,Pi.add_def] using analyticAt_const.add hs

noncomputable def firstFrame {P : Parameters} (C : Curve P) (j : ℕ) (c : ℂ → ℂ) (z : ℂ) : Mat :=
  outer C j z*(1+single 1 0 (c z))⁻¹

theorem firstFrame_unit {P : Parameters} (C : Curve P) (j : ℕ) (c : ℂ → ℂ) (z : ℂ) :
    IsUnit (firstFrame C j c z) :=
  (outer_unit C j z).mul ((Matrix.isUnit_nonsing_inv_iff).mpr (unit_elementary 1 0 (by norm_num) (c z)))

theorem firstFrame_analyticAt {P : Parameters} (C : Curve P) (j : ℕ) {c : ℂ → ℂ} {z : ℂ}
    (hz : z.im ≠ 0) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (firstFrame C j c) z :=
  (outer_analyticAt C j hz).mul (analyticAt_matrix_inv (elementary_analyticAt 1 0 hc)
    (unit_elementary 1 0 (by norm_num) (c z)))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

