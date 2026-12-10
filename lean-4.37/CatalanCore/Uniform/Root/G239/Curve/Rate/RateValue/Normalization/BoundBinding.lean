module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.SelectedAssembly
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

theorem rate_bound_error_budget :
    (∑ i,|rateIntegralWeight i| * rateIntegralError i)≤(1/10000000:ℝ) := by
  norm_num [Fin.sum_univ_succ,rateIntegralWeight,rateIntegralError]

theorem selected_rate_integral_affine (R : (i:Fin 9) → RatePathRoot selectedParameter i) (i : Fin 9) :
    |ratePathIntegral (fun j => (R j).value) i-rateCentreApprox i-
      affineFamilyParameter selectedParameter*rateFirstApprox i|≤rateIntegralError i :=
  rate_path_integral_bounds selectedParameter i (R i)

theorem selected_rate_proof : (6519.75127:ℝ)*4^2≤ selectedCurve.rate := by
  obtain ⟨R,hR⟩:=family_rate_path_roots selectedParameter selectedCurve.y selected_marked_enumeration
  exact selected_rate_of_chart_bounds (fun i => (R i).value) (fun i => (R i).continuous) hR
    rateIntegralError (selected_rate_integral_affine R) rate_bound_error_budget

#print axioms rate_bound_error_budget
#print axioms selected_rate_proof
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
