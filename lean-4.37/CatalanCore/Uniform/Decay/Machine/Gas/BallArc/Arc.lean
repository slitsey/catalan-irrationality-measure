module

public import CatalanCore.Decay.ComplexEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.BallArcAux

open MeasureTheory Set Metric CatalanCore.Decay.ComplexEnergy

/-- The inverse Hölder condition controls the volume of every ball preimage by
its diameter. Measurability is asked only on the source interval. -/
theorem arc_ballMajA {γ : ℝ → ℂ} {I : Set ℝ} {b C α : ℝ}
    (hI : MeasurableSet I)
    (hb : 0 < b) (hα : 0 < α)
    (hm : AEMeasurable γ (volume.restrict (I)))
    (hbound : ∀ t ∈ I, ‖γ t‖ ≤ b)
    (hinv : ∀ s ∈ I, ∀ t ∈ I,
      |s-t| ≤ C * ‖γ s - γ t‖^α) :
    BallMajA ((volume.restrict (I)).map γ) b (max C 0 * 2^α) α := by
  refine ⟨hb, mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _), hα, ?_, ?_⟩
  · rw [Measure.map_apply_of_aemeasurable hm isClosed_closedBall.measurableSet.compl,
      Measure.restrict_apply' hI]
    apply measure_mono_null (t := ∅) _ (measure_empty)
    intro t ht
    have hmem : γ t ∈ closedBall (0 : ℂ) b := by
      simpa only [mem_closedBall, dist_zero_right] using hbound t ht.2
    exact ht.1 hmem
  · intro c r hr
    rw [Measure.map_apply_of_aemeasurable hm isClosed_closedBall.measurableSet,
      Measure.restrict_apply' hI]
    apply (Real.volume_le_diam _).trans
    apply ediam_le_of_forall_dist_le
    intro s hs t ht
    have hsγ : dist (γ s) c ≤ r := hs.1
    have htγ : dist (γ t) c ≤ r := ht.1
    have hdist : ‖γ s - γ t‖ ≤ 2*r := by
      rw [← dist_eq_norm]
      have htri := dist_triangle (γ s) c (γ t)
      rw [dist_comm c (γ t)] at htri
      linarith
    calc
      dist s t = |s-t| := Real.dist_eq _ _
      _ ≤ C * ‖γ s - γ t‖^α := hinv s hs.2 t ht.2
      _ ≤ max C 0 * ‖γ s - γ t‖^α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ max C 0 * (2*r)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le) (le_max_right _ _)
      _ = (max C 0 * 2^α) * r^α := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
        ring

#print axioms arc_ballMajA

end CatalanCore.Uniform.Decay.Machine.BallArcAux

