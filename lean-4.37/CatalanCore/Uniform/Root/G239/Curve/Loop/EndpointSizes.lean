module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointChecks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootChecks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootConditions
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEndpoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve

theorem endpoint_approximation_bounds :
    (55/10:ℝ)<(zeroApprox 1).re ∧ (zeroApprox 1).re<56/10 ∧
    (13/10:ℝ)<(oneApprox 1).re ∧ (oneApprox 1).re<14/10 ∧
    (5/10:ℝ)<(threeApprox 1).re ∧ (threeApprox 1).re<7/10 := by
  have h0 := endpointBetweenCheck_sound unitU (rootCheck_valid zeroRoot_checked).1 rfl 55 56 10
    endpoint_positions_checked.1
  have h1 := endpointBetweenCheck_sound oneU (rootCheck_valid oneRoot_checked).1 rfl 13 14 10
    endpoint_positions_checked.2.1
  have h3 := endpointBetweenCheck_sound threeU (rootCheck_valid threeRoot_checked).1 rfl 5 7 10
    endpoint_positions_checked.2.2
  exact ⟨h0.1,h0.2,h1.1,h1.2,h3.1,h3.2⟩

theorem endpoint_root_sizes (t : NodeParameter) (u0 y1 u3 : ℂ)
    (h0 : ‖u0-zeroApprox 1‖≤1/1000) (h1 : ‖y1-oneApprox 1‖≤1/10000)
    (h3 : ‖u3-threeApprox 1‖≤1/1000) :
    3<((familyData t).yw+(1/2:ℂ)*u0).re ∧
    ((familyData t).yw+(1/2:ℂ)*u3).re<y1.re ∧
    y1.re<((familyData t).yw+(1/2:ℂ)*u0).re ∧
    0<((familyData t).yw+(1/2:ℂ)*u3).re := by
  have he0 : |u0.re-(zeroApprox 1).re|≤1/1000 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (u0-zeroApprox 1)).trans h0
  have he1 : |y1.re-(oneApprox 1).re|≤1/10000 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (y1-oneApprox 1)).trans h1
  have he3 : |u3.re-(threeApprox 1).re|≤1/1000 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (u3-threeApprox 1)).trans h3
  have ha0 := abs_le.mp he0
  have ha1 := abs_le.mp he1
  have ha3 := abs_le.mp he3
  obtain ⟨hb0,hb0',hb1,hb1',hb3,hb3'⟩ := endpoint_approximation_bounds
  obtain ⟨hw,hw'⟩ := family_yw_real_coarse t
  have hrhalf : (1/2:ℂ).re=(1/2:ℝ) := by norm_num
  have hihalf : (1/2:ℂ).im=0 := by norm_num
  simp only [Complex.add_re,Complex.mul_re,hrhalf,hihalf,zero_mul,sub_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [ha0.1,ha0.2,ha1.1,ha1.2,ha3.1,ha3.2]

#print axioms endpoint_root_sizes
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
