module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
@[expose] public section
set_option autoImplicit false
open Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def rowGermProduct (p : Beta.Tuple) (S : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z+S z)^(-p.g)*(1-1/z)^p.h*z^(-p.C)

theorem rowGermProduct_analytic_ne (p : Beta.Tuple) {S : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hS : AnalyticAt ℂ S z) (hQ : z+S z ≠ 0) :
    AnalyticAt ℂ (rowGermProduct p S) z ∧ rowGermProduct p S z ≠ 0 := by
  have hA := Weights.one_sub_inv_ne_zero hz h1
  exact ⟨(((analyticAt_id.add hS).zpow hQ).mul
    ((analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)).zpow hA)).mul (analyticAt_id.zpow hz),
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hQ) (zpow_ne_zero _ hA)) (zpow_ne_zero _ hz)⟩

theorem rowGermProduct_add (p q : Beta.Tuple) (S : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hQ : z+S z ≠ 0) :
    rowGermProduct (StepsProof.addTuple p q) S z = rowGermProduct p S z*rowGermProduct q S z := by
  have hA := Weights.one_sub_inv_ne_zero hz h1
  simp only [rowGermProduct,StepsProof.addTuple,neg_add,zpow_add₀ hz,zpow_add₀ hA,zpow_add₀ hQ]
  ring

theorem rowGermProduct_tuple (P : Parameters) (j : ℕ) (o : Offset P) (S : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hQ : z+S z ≠ 0) :
    rowGermProduct (Beta.tuple P j o) S z = rowGermProduct (Beta.nominal P j) S z*rowGermProduct (offset P o) S z := by
  rw [StepsProof.tuple_add_offset,rowGermProduct_add _ _ S hz h1 hQ]
  rfl

/-- The tuple identities used in Factors work for any nonzero analytic root germ. -/
theorem rowGermProduct_nominal (P : Parameters) (j : ℕ) (S : ℂ → ℂ) (z : ℂ) :
    rowGermProduct (Beta.nominal P j) S z = rowGermProduct (Beta.nominal P 1) S z^j := by
  have hg : (Beta.nominal P j).g = (Beta.nominal P 1).g*(j : ℤ) := by simp [Beta.nominal,Parameters.g]
  have hh : (Beta.nominal P j).h = (Beta.nominal P 1).h*(j : ℤ) := by simp [Beta.nominal,Parameters.h]
  have hC : (Beta.nominal P j).C = (Beta.nominal P 1).C*(j : ℤ) := by
    simp [Beta.nominal,Parameters.C,Parameters.L,Parameters.n,Parameters.b,Parameters.q,Parameters.g]
    ring
  simp only [rowGermProduct,hg,hh,hC,← neg_mul,zpow_mul,zpow_natCast,mul_pow]

theorem germRawRow_product (p : Beta.Tuple) (t : ℂ) (right : Bool) (S : ℂ → ℂ) (z : ℂ) :
    germRawRow p t right S z = -(Real.pi*Complex.I)*(if right then t/2 else 1)/S z*rowGermProduct p S z := by
  unfold germRawRow rowGermProduct
  ring

theorem germRawRow_norm_unit (p : Beta.Tuple) (t : ℂ) (ht : ‖t‖ = 1) (right : Bool)
    (S : ℂ → ℂ) (z v : ℂ) :
    ‖v*germRawRow p t right S z‖ = ‖v*germRawRow p 1 right S z‖ := by
  cases right <;> simp [germRawRow,norm_mul,norm_div,ht]

theorem rowGermProduct_real (p : Beta.Tuple) (S : ℂ → ℂ) (x : ℝ) (hS : S x = Beta.sq x) :
    rowGermProduct p S x = Seams.rowProduct p x := by
  simp only [rowGermProduct,Seams.rowProduct,hS,Beta.z₂]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

