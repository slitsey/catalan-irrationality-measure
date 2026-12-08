module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ClockMeasure
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable def conjugateFunction (f : ℂ → ℂ) : ℂ → ℂ := conj ∘ f ∘ conj

theorem conjugateFunction_deriv (f : ℂ → ℂ) (z : ℂ) :
    deriv (conjugateFunction f) z = conj (deriv f (conj z)) := by
  change deriv (conj ∘ f ∘ conj) z = _
  rw [deriv_conj_conj]
  rfl

theorem conjugateFunction_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (conjugateFunction f) (conj ⁻¹' U) := by
  intro z hz
  have hd := (hf.differentiableAt (hU.mem_nhds hz)).conj_conj
  have hh : DifferentiableAt ℂ (conjugateFunction f) z := by
    simpa only [conjugateFunction, Complex.conj_conj] using hd
  exact hh.differentiableWithinAt

noncomputable def reflectLeg (L : AnalyticLeg) : AnalyticLeg where
  γ := conjugateFunction L.γ
  W := conj ⁻¹' L.W
  isOpen_W := L.isOpen_W.preimage Complex.continuous_conj
  Icc_subset := by intro t ht; simpa using L.Icc_subset t ht
  differentiableOn := conjugateFunction_differentiableOn L.isOpen_W L.differentiableOn
  deriv_ne_zero := by
    intro t ht
    rw [conjugateFunction_deriv]
    simpa using L.deriv_ne_zero t ht
  injOn := by
    intro s hs t ht he
    have hh := congrArg conj he
    have heq : L.γ (s : ℂ) = L.γ (t : ℂ) := by simpa [conjugateFunction, Function.comp_def] using hh
    exact L.injOn hs ht heq

theorem reflectLeg_deriv (L : AnalyticLeg) (z : ℂ) :
    deriv (reflectLeg L).γ z = conj (deriv L.γ (conj z)) := conjugateFunction_deriv L.γ z

/-- Reflection of the actual charge has the reflected Cauchy transform. -/
theorem cauchyTransform_conjugate (μ : Measure ℂ) (z : ℂ) :
    cauchyTransform (μ.map conj) z = conj (cauchyTransform μ (conj z)) := by
  unfold cauchyTransform
  have hk : Measurable (fun s : ℂ => (z-s)⁻¹) := (measurable_const.sub measurable_id).inv
  rw [integral_map Complex.continuous_conj.measurable.aemeasurable hk.aestronglyMeasurable, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.cauchyTransform_conjugate
