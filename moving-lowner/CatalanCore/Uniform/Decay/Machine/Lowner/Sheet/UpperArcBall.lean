module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Particle
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Arc

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Decay.ComplexEnergy
open CatalanCore.Uniform.Decay.Machine.Lowner
open scoped ComplexConjugate

 theorem upperArc_ballMajA {γ : ℝ → ℂ} {a b R C : ℝ} (hR : 0 < R)
    (hm : Measurable γ) (hbound : ∀ t ∈ Icc a b, ‖γ t‖ ≤ R)
    (hchord : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s-t| ≤ C*‖γ s-γ t‖) :
    BallMajA (Energy.upperArc γ a b) R ((1/Real.pi)*(max C 0*2)) 1 := by
  have hh := BallArcAux.arc_ballMajA (α := 1) measurableSet_Ioc hR (by norm_num)
    hm.aemeasurable (fun t ht => hbound t ⟨ht.1.le,ht.2⟩)
    (fun s hs t ht => by simpa only [Real.rpow_one] using hchord s ⟨hs.1.le,hs.2⟩ t ⟨ht.1.le,ht.2⟩)
  simpa only [Energy.upperArc,Real.rpow_one] using BallArcAux.smul hh (1/Real.pi) (by positivity)

 theorem upperArc_exists_ball {γ : ℝ → ℂ} {a b C : ℝ} (hm : Measurable γ)
    (hc : ContinuousOn γ (Icc a b))
    (hchord : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s-t| ≤ C*‖γ s-γ t‖) :
    ∃ R A : ℝ, BallMajA (Energy.upperArc γ a b) R A 1 := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  exact ⟨max R 1, (1/Real.pi)*(max C 0*2),upperArc_ballMajA (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    hm (fun t ht => (hR _ ⟨t,ht,rfl⟩).trans (le_max_left _ _)) hchord⟩

 theorem upperArc_support {γ : ℝ → ℂ} {a b : ℝ} (hm : Measurable γ)
    (hc : ContinuousOn γ (Icc a b)) : (Energy.upperArc γ a b).support ⊆ γ '' Icc a b := by
  let K := γ '' Icc a b
  have hK : IsClosed K := (isCompact_Icc.image_of_continuousOn hc).isClosed
  apply Measure.support_subset_of_isClosed hK
  apply Measure.ae_smul_measure
  exact (ae_map_iff hm.aemeasurable hK.measurableSet).mpr
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩))

 theorem arcPair_symmetric (γ : ℝ → ℂ) (a b : ℝ) :
    (Energy.arcPair γ a b).map conj = Energy.arcPair γ a b := by
  have hh := particleMeasure_symmetric (Energy.upperArc γ a b) 0
  simpa only [particleMeasure,Measure.map_zero,add_zero,Energy.arcPair] using hh

 theorem arcPair_ballMajA {γ : ℝ → ℂ} {a b R A : ℝ}
    (h : BallMajA (Energy.upperArc γ a b) R A 1) :
    BallMajA (Energy.arcPair γ a b) R (A+A) 1 :=
  BallArcAux.add h (ballMajA_conjugate h)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperArc_exists_ball
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperArc_support
