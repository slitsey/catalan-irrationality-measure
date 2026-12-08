module

public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Arc
public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Operations
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.BallArcAux

open MeasureTheory Set Metric CatalanCore.Decay.ComplexEnergy
open scoped ENNReal

/-- Lebesgue measure of a bounded real interval, viewed in the complex plane. -/
theorem real_interval_ballMajA (a d : ℝ) :
    BallMajA ((volume.restrict (Icc a d)).map Complex.ofReal)
      (1 + |a| + |d|) 2 1 := by
  have hb : 0 < 1 + |a| + |d| := by positivity
  have hh := arc_ballMajA (γ := Complex.ofReal) (I := Icc a d)
    (b := 1 + |a| + |d|) (C := 1) (α := 1) measurableSet_Icc hb (by norm_num)
    Complex.continuous_ofReal.measurable.aemeasurable
    (fun t ht => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> linarith [ht.1, ht.2, neg_le_abs a, le_abs_self d, abs_nonneg a, abs_nonneg d])
    (fun s hs t ht => by
      simp only [one_mul, Real.rpow_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact le_rfl)
  norm_num only [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), Real.rpow_one, one_mul] at hh
  exact hh

/-- Any bounded nonnegative density on a bounded real interval has exponent one.
The density may be arbitrary off the interval; only an a.e. upper bound is used. -/
theorem real_density_ballMajA (a d M : ℝ) (hM : 0 ≤ M) (f : ℝ → ℝ≥0∞)
    (hf : f ≤ᵐ[volume.restrict (Icc a d)] fun _ => ENNReal.ofReal M) :
    BallMajA (((volume.restrict (Icc a d)).withDensity f).map Complex.ofReal)
      (1 + |a| + |d|) (2*M) 1 := by
  have hdom : (volume.restrict (Icc a d)).withDensity f ≤
      (ENNReal.ofReal M) • (volume.restrict (Icc a d)) := by
    rw [← withDensity_const]
    exact withDensity_mono hf
  have hmapped := Measure.map_mono hdom Complex.continuous_ofReal.measurable
  rw [Measure.map_smul _ Complex.continuous_ofReal.measurable.aemeasurable] at hmapped
  have hh := dominated (smul (real_interval_ballMajA a d) M hM) hmapped
  simpa only [mul_comm M 2] using hh

#print axioms real_interval_ballMajA
#print axioms real_density_ballMajA

end CatalanCore.Uniform.Decay.Machine.BallArcAux


