module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.HalfBoundary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set RateIntegrals

theorem halfPhysical_difference (u v : Fin 3 → ℝ → ℂ) (k : Fin 4) (s : ℝ) :
    halfPhysical u k s-halfPhysical v k s=
      if hk : k.val<3 then (s:ℂ)^2*(u ⟨k.val,hk⟩ s-v ⟨k.val,hk⟩ s)
      else -(s:ℂ)^2*∑ i, (u i s-v i s) := by
  fin_cases k <;> norm_num [halfPhysical,Fin.sum_univ_succ] <;> ring

theorem half_endpoint_centre (k : Fin 4) : halfPhysical halfApprox k 1=halfRootCentre k := by
  fin_cases k <;> norm_num [halfPhysical,halfRootCentre,halfApprox,halfReference,rootSum,
    halfSeed,seedFunction,infinityPath,Fin.sum_univ_succ] <;> ring

theorem half_endpoint_close (t : NodeParameter) (H : HalfChartRoots t) (k : Fin 4) :
    ‖halfPhysical H.u k 1-halfRootCentre k‖≤3/1000000 := by
  rw [← half_endpoint_centre,halfPhysical_difference]
  by_cases hk : k.val<3
  · rw [dif_pos hk]
    simpa using (H.close ⟨k.val,hk⟩ 1 (by norm_num)).trans (by norm_num : (1:ℝ)/1000000≤3/1000000)
  · rw [dif_neg hk]
    simp only [Complex.ofReal_one,one_pow,neg_one_mul,norm_neg]
    calc
      _≤∑ i : Fin 3, ‖H.u i 1-halfApprox i 1‖ := norm_sum_le _ _
      _≤∑ _ : Fin 3, (1/1000000:ℝ) := Finset.sum_le_sum (fun i _ => H.close i 1 (by norm_num))
      _=_ := by norm_num
#print axioms half_endpoint_close
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
