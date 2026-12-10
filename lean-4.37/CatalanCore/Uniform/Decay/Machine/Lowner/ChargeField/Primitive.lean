module

public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Potential

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology Complex

/-- The derivative assumption in the potential theorem follows directly from
an explicit holomorphic primitive, with no potential identity as input. -/
theorem derivative_of_primitive {K : Set ℂ} (hK : IsClosed K)
    {u : ℂ → ℝ} {F G : ℂ → ℂ}
    (huF : ∀ z : ℂ, 0 < z.im → z ∉ K → u z = (F z).re)
    (hF : ∀ z : ℂ, 0 < z.im → z ∉ K →
      HasDerivAt F (-2 * (G z + (Real.pi : ℂ) * I)) z) :
    ∀ z : ℂ, 0 < z.im → z ∉ K → HasFDerivAt u
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-2 * (G z + (Real.pi : ℂ) * I)))) z := by
  intro z hz hzk
  have hd := reCLM.hasFDerivAt.comp z ((hF z hz hzk).hasFDerivAt.restrictScalars ℝ)
  have he : HasFDerivAt (fun w => (F w).re)
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-2 * (G z + (Real.pi : ℂ) * I)))) z := by
    refine hd.congr_fderiv ?_
    ext w
    simp [mul_comm]
  apply he.congr_of_eventuallyEq
  have hop : IsOpen {w : ℂ | 0 < w.im ∧ w ∉ K} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter hK.isOpen_compl
  filter_upwards [hop.mem_nhds (show z ∈ {w : ℂ | 0 < w.im ∧ w ∉ K} from ⟨hz, hzk⟩)] with w hw
  exact huF w hw.1 hw.2

end CatalanCore.Uniform.Decay.Machine.LownerField
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.derivative_of_primitive
