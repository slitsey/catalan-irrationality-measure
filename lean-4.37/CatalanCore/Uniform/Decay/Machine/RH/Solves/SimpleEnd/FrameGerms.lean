module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem frame_entry_analytic {G : ℂ → Mat} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (r a : Fin 4) : AnalyticAt ℂ (fun z => G z r a) x := by
  let L : Mat →ₗ[ℂ] ℂ :=
    { toFun := fun M => M r a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.toContinuousLinearMap.analyticAt _).comp hG

theorem frame_row_product_analytic {v : ℂ → Fin 4 → ℂ} {G : ℂ → Mat} {x : ℂ}
    (hv : AnalyticAt ℂ v x) (hG : AnalyticAt ℂ G x) :
    AnalyticAt ℂ (fun z => v z ᵥ* G z) x := by
  apply AnalyticAt.pi
  intro a
  change AnalyticAt ℂ (fun z => ∑ r : Fin 4, v z r * G z r a) x
  apply Finset.analyticAt_fun_sum
  intro r _
  exact (analyticAt_pi_iff.mp hv r).mul (frame_entry_analytic hG r a)

theorem frame_row_cancel {F G J : Mat} {v w : Fin 4 → ℂ}
    (hF : IsUnit F) (hG : IsUnit G) (hFG : F * J = G) (hvw : v ᵥ* J = w) :
    v ᵥ* F⁻¹ = w ᵥ* G⁻¹ := by
  have hFi := Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det _).mp hF)
  have hGi := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hj : F⁻¹ * G = J := by rw [← hFG, ← Matrix.mul_assoc, hFi]; simp
  have hi : F⁻¹ = J * G⁻¹ := by rw [← hj, Matrix.mul_assoc, hGi]; simp
  rw [hi, ← Matrix.vecMul_vecMul, hvw]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
