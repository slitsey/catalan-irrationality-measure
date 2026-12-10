module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
@[expose] public section
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem single_analyticAt (a b : Fin 4) {c : ℂ → ℂ} {z : ℂ} (hc : AnalyticAt ℂ c z) :
    AnalyticAt ℂ (fun w => (single a b (c w) : Mat)) z := by
  apply analyticAt_matrix_of_entries
  intro r s
  by_cases ha : a = r <;> by_cases hb : b = s
  all_goals first
    | simpa [Matrix.single_apply,ha,hb] using hc
    | simpa [Matrix.single_apply,ha,hb] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
