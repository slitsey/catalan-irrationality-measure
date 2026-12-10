module

public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric CatalanCore.Decay.ComplexEnergy
open scoped ENNReal

noncomputable def arcCharge (γ : ℝ → ℂ) (T : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (1 / Real.pi)) • ((volume.restrict (Icc (0 : ℝ) T)).map γ)

noncomputable def particleMeasure (μ : Measure ℂ) (m : Measure ℝ) : Measure ℂ :=
  μ + μ.map (starRingEnd ℂ) + m.map Complex.ofReal

private theorem conjugate_preimage_ball (c : ℂ) (r : ℝ) :
    (starRingEnd ℂ) ⁻¹' closedBall c r = closedBall ((starRingEnd ℂ) c) r := by
  ext z
  simp only [mem_preimage, mem_closedBall, dist_eq_norm]
  have he : (starRingEnd ℂ) z - c = (starRingEnd ℂ) (z - (starRingEnd ℂ) c) := by simp
  rw [he, Complex.norm_conj]

theorem ballMajA_conjugate {μ : Measure ℂ} {b A α : ℝ} (h : BallMajA μ b A α) :
    BallMajA (μ.map (starRingEnd ℂ)) b A α := by
  have hm : Measurable (starRingEnd ℂ) := (by fun_prop : Continuous (starRingEnd ℂ)).measurable
  refine ⟨h.b_pos, h.A_nonneg, h.α_pos, ?_, ?_⟩
  · rw [Measure.map_apply hm isClosed_closedBall.measurableSet.compl, preimage_compl, conjugate_preimage_ball]
    simpa only [map_zero] using h.supp
  · intro c r hr
    rw [Measure.map_apply hm isClosed_closedBall.measurableSet, conjugate_preimage_ball]
    exact h.maj _ _ hr

theorem particleMeasure_symmetric (μ : Measure ℂ) (m : Measure ℝ) :
    Measure.map (starRingEnd ℂ) (particleMeasure μ m) = particleMeasure μ m := by
  have hm : Measurable (starRingEnd ℂ) := (by fun_prop : Continuous (starRingEnd ℂ)).measurable
  have hcc : (μ.map (starRingEnd ℂ)).map (starRingEnd ℂ) = μ := by
    rw [Measure.map_map hm hm]
    have he : (starRingEnd ℂ) ∘ (starRingEnd ℂ) = id := by funext z; simp
    rw [he, Measure.map_id]
  have hreal : (m.map Complex.ofReal).map (starRingEnd ℂ) = m.map Complex.ofReal := by
    rw [Measure.map_map hm Complex.continuous_ofReal.measurable]
    congr 1
    funext x
    simp
  unfold particleMeasure
  rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm, hcc, hreal]
  abel

/-- The Im-W parameter arc has a linear ball majorant from its chord bound. -/
theorem arcCharge_ballMajA {γ : ℝ → ℂ} {T b C : ℝ} (hb : 0 < b)
    (hm : AEMeasurable γ (volume.restrict (Icc (0 : ℝ) T)))
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ b)
    (hchord : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, |s-t| ≤ C * ‖γ s - γ t‖) :
    BallMajA (arcCharge γ T) b ((1/Real.pi) * (max C 0 * 2)) 1 := by
  have hh := BallArcAux.arc_ballMajA (α := 1) measurableSet_Icc hb (by norm_num) hm hbound
    (fun s hs t ht => by simpa only [Real.rpow_one] using hchord s hs t ht)
  have hp := BallArcAux.smul hh (1/Real.pi) (by positivity)
  simpa only [arcCharge, Real.rpow_one] using hp

/-- Arc, reflected arc, and bounded nonnegative real density have exponent one. -/
theorem particleMeasure_ballMajA {μ : Measure ℂ} {b A : ℝ} (hμ : BallMajA μ b A 1)
    (a d M : ℝ) (hM : 0 ≤ M) (f : ℝ → ℝ≥0∞)
    (hf : f ≤ᵐ[volume.restrict (Icc a d)] fun _ => ENNReal.ofReal M) :
    BallMajA (particleMeasure μ ((volume.restrict (Icc a d)).withDensity f))
      (max b (1+|a|+|d|)) (A+A+2*M) 1 := by
  have hp := BallArcAux.enlarge hμ (le_max_left b (1+|a|+|d|)) le_rfl
  have hn := BallArcAux.enlarge (ballMajA_conjugate hμ) (le_max_left b (1+|a|+|d|)) le_rfl
  have hr := BallArcAux.enlarge (BallArcAux.real_density_ballMajA a d M hM f hf)
    (le_max_right b (1+|a|+|d|)) le_rfl
  exact BallArcAux.add (BallArcAux.add hp hn) hr

theorem finite_of_ballMajA {μ : Measure ℂ} {b A α : ℝ} (h : BallMajA μ b A α) : IsFiniteMeasure μ :=
  ⟨(BallArcAux.mass_le h).trans_lt ENNReal.ofReal_lt_top⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.particleMeasure_symmetric
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.particleMeasure_ballMajA
