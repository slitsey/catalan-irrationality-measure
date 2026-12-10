module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Inverse

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem rootCheck_valid {bases : Powers} {width scale : ℕ} {d : Normalized}
    {params : ParameterJets} {input : RootInput}
    (h : rootCheck bases width scale d params input=true) :
    input.approximation.valid=true ∧ input.inverse.valid=true := by
  dsimp only [rootCheck] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

/-- The same approximate inverse scales every Taylor coefficient; cancel it only after
its derivative lower bound proves it nonzero. -/
theorem newton_bounds_of_scaled_coefficients (A B C D E J : ℂ) (r L : ℝ)
    (hr : 0≤r) (hL : 0<L) (hB : L≤‖J*B‖)
    (hres : ‖J*A‖≤L*r/2)
    (hderiv : 2*‖J*C‖*r+3*‖J*D‖*r^2+4*‖J*E‖*r^3≤L/2) :
    B≠0 ∧ ‖A/B‖≤(1/2:ℝ)*r ∧
      2*‖C‖*r+3*‖D‖*r^2+4*‖E‖*r^3≤(1/2:ℝ)*‖B‖ := by
  have hJB : 0<‖J*B‖ := hL.trans_le hB
  have hnJB : J*B≠0 := norm_pos_iff.mp hJB
  have hJn : J≠0 := (mul_ne_zero_iff.mp hnJB).1
  have hBn : B≠0 := (mul_ne_zero_iff.mp hnJB).2
  have hJ : 0<‖J‖ := norm_pos_iff.mpr hJn
  have hb : 0<‖B‖ := norm_pos_iff.mpr hBn
  simp only [norm_mul] at hB hres hderiv
  refine ⟨hBn,?_,?_⟩
  · rw [norm_div]
    apply (div_le_iff₀ hb).2
    apply (mul_le_mul_iff_left₀ hJ).mp
    nlinarith
  · apply (mul_le_mul_iff_left₀ hJ).mp
    nlinarith

#print axioms rootCheck_valid
#print axioms newton_bounds_of_scaled_coefficients
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
