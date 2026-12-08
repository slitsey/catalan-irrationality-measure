module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Rat

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology

/-- A continuous real function with countable image on an interval is constant there. -/
theorem constant_of_countable_positive_image {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hc : (f '' Ioi 0).Countable) :
    ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), f a = f b := by
  have hconn := isPreconnected_Ioi.image f hf
  have hno : ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), ¬ f a < f b := by
    intro a ha b hb hlt
    have hsub : Ioo (f a) (f b) ⊆ f '' Ioi 0 := by
      intro v hv
      exact hconn.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hv.1.le, hv.2.le⟩
    have hzero : volume (Ioo (f a) (f b)) = 0 := measure_mono_null hsub (hc.measure_zero volume)
    have hpos : 0 < volume (Ioo (f a) (f b)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    exact hpos.ne' hzero
  intro a ha b hb
  exact le_antisymm (le_of_not_gt (hno b hb a ha)) (le_of_not_gt (hno a ha b hb))

/-- Closed countable exceptions do not obstruct a continuous function whose derivative is zero elsewhere. -/
theorem vertical_constant {f : ℝ → ℝ} {E : Set ℝ}
    (hEc : IsClosed E) (hE : E.Countable) (hf : ContinuousOn f (Ioi 0))
    (hd : ∀ t > (0 : ℝ), t ∉ E → HasDerivAt f 0 t) :
    ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), f a = f b := by
  have hU : IsOpen (Ioi (0 : ℝ) \ E) := isOpen_Ioi.sdiff hEc
  have hcount : (f '' Ioi 0).Countable := by
    apply ((hE.image f).union (countable_range (fun q : ℚ => f (q : ℝ)))).mono
    rintro v ⟨t, ht, rfl⟩
    by_cases he : t ∈ E
    · exact Or.inl ⟨t, he, rfl⟩
    · have htU : t ∈ Ioi (0 : ℝ) \ E := ⟨ht, he⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
      obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (by linarith : t - ε < t + ε)
      have hqt : (q : ℝ) ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hdiff : DifferentiableOn ℝ f (Metric.ball t ε) := by
        intro u hu
        exact (hd u (hball hu).1 (hball hu).2).differentiableAt.differentiableWithinAt
      have hder : (Metric.ball t ε).EqOn (deriv f) 0 := by
        intro u hu
        exact (hd u (hball hu).1 (hball hu).2).deriv
      have heq : f (q : ℝ) = f t := (Metric.isOpen_ball : IsOpen (Metric.ball t ε)).is_const_of_deriv_eq_zero
        (convex_ball t ε).isPreconnected hdiff hder hqt (Metric.mem_ball_self hε)
      exact Or.inr ⟨q, heq⟩
  exact constant_of_countable_positive_image hf hcount

end CatalanCore.Uniform.Decay.Machine.LownerField
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.vertical_constant

