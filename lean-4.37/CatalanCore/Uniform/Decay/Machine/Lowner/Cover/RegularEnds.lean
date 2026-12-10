module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.EndsAssembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryOdd

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- The regular-crossing three-end theorem. The real trace and analytic extension are
Trace's outputs; the negative raw-lift anchor selects its positive-height deck mate. -/
theorem exists_sphere_ends_regular_crossing (ξ η J : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {W K : ℂ → ℂ} {boundary : ℝ → ℂ} {U : ℝ → ℝ}
    (hrep : ∀ w ∈ upper, W w = Trace.potential ξ η charges w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hK : AnalyticAt ℂ K ((-(Primitive.w ξ η J)⁻¹ : ℝ) : ℂ))
    (hKd : deriv K ((-(Primitive.w ξ η J)⁻¹ : ℝ) : ℂ) ≠ 0)
    (hKe : K =ᶠ[𝓝[upper] ((-(Primitive.w ξ η J)⁻¹ : ℝ) : ℂ)] W)
    (htrace : ∀ r : ℝ, r ≠ 0 → Tendsto W (𝓝[upper] (r : ℂ)) (𝓝 (boundary r)))
    (hreal : ∀ r : ℝ, r ≠ 0 → (boundary r).re =
      if 0 < r then U (ξ+(η/2)*(r-r⁻¹)) else -U (ξ+(η/2)*(r-r⁻¹)))
    (hU : ∀ t, U t = 0 → t = J)
    (hanchor : (boundary (Primitive.w ξ η J)).im < 0) :
    ∃ E : Arc.Ends W (OnePoint ℂ), E.embed = sphereEmbed ∧
      E.point = spherePoints (-(Primitive.w ξ η J)⁻¹) ∧
      0 < E.height 0 ∧ E.height 0 ≠ ⊤ ∧ E.height 1 = ⊤ ∧ E.height 2 = ⊤ := by
  let j : ℝ := -(Primitive.w ξ η J)⁻¹
  have hr : Primitive.w ξ η J ≠ 0 := ne_of_gt (Primitive.w_positive ξ η J hη)
  have hj : j ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr)
  have hzero := selected_finite_end ξ η J hη (physical_zero_of_trace ξ η J hU hreal) hanchor
  obtain ⟨E, hemb, hepoints, hheight, hinf, hzeroend⟩ :=
    exists_sphere_ends_of_trace ξ η charges hη hj hrep hodd hK hKd hKe htrace hzero
  have hKboundary := boundary_eq_extension j hj hK hKe (htrace j hj)
  have hbodd := boundary_odd_of_limits hodd htrace hr
  have hpositive : 0 < (K (j : ℂ)).im := by
    rw [hKboundary]
    change 0 < (boundary (-(Primitive.w ξ η J)⁻¹)).im
    rw [hbodd, Complex.neg_im]
    exact neg_pos.mpr hanchor
  refine ⟨E, hemb, hepoints, ?_, ?_, hinf, hzeroend⟩
  · rw [hheight]
    exact_mod_cast hpositive
  · rw [hheight]
    simp

#print axioms exists_sphere_ends_regular_crossing

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
