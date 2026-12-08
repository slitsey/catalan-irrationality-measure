module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Measure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.ArcMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes

/-- The actual projected arc and its first/second primitives; no integrated identity. -/
structure ArcData (J vJ : ℝ) where
  a : ℝ
  b : ℝ
  ordered : a ≤ b
  gamma : ℝ → ℂ
  dGamma : ℝ → ℂ
  W : ℝ → ℂ
  V : ℝ → ℂ
  measurable : Measurable gamma
  continuous : ContinuousOn gamma (Icc a b)
  W_continuous : ContinuousOn W (Icc a b)
  V_continuous : ContinuousOn V (Icc a b)
  gamma_derivative : ∀ t ∈ Ioo a b, HasDerivAt gamma (dGamma t) t
  W_derivative : ∀ t ∈ Ioo a b, HasDerivAt W Complex.I t
  V_derivative : ∀ t ∈ Ioo a b, HasDerivAt V (W t*dGamma t) t
  nonnegative : ∀ t ∈ Ioc a b, 0 ≤ (gamma t).im
  start : gamma a=(J:ℂ)
  start_W : (W a).re=0
  start_V : (V a).re=vJ
  tip_W : W b=0
  tip_V : V b=0

 theorem ArcData.moment {J vJ : ℝ} (A : ArcData J vJ) :
    (∫ t in A.a..A.b, (A.gamma t).im) = -vJ := by
  have hm := Energy.arc_moment_tip A.ordered A.continuous A.W_continuous A.V_continuous
    A.gamma_derivative A.W_derivative A.V_derivative
    ((A.continuous.mul continuousOn_const).intervalIntegrable_of_Icc A.ordered)
    A.tip_W A.tip_V (by rw [A.start]; rfl) A.start_W
  rw [A.start_V] at hm
  exact hm

 theorem charge_moment {σ realCharge : Measure ℂ} [IsFiniteMeasure σ]
    {b A alpha J vJ : ℝ} (hσ : CatalanCore.Decay.ComplexEnergy.BallMajA σ b A alpha)
    (arc : ArcData J vJ) (hs : σ=Energy.arcPair arc.gamma arc.a arc.b+realCharge)
    (hr : ∀ᵐ z ∂realCharge, z.im=0) :
    Real.pi*(∫ z, |z.im| ∂σ) = -2*vJ := by
  have hi := Energy.imag_integrable hσ
  rw [hs] at hi
  have hz : (∫ z : ℂ, |z.im| ∂realCharge)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hr] with z hz
    simp [hz]
  have hiArc : IntegrableOn (fun t => |(arc.gamma t).im|) (Ioc arc.a arc.b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le arc.ordered).mp
      (((Complex.continuous_im.comp_continuousOn arc.continuous).abs).intervalIntegrable_of_Icc arc.ordered)
  rw [hs,integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,hz,add_zero,
    Energy.arcPair_im_integral arc.measurable arc.ordered hiArc arc.nonnegative,arc.moment]
  ring
#print axioms charge_moment
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded
