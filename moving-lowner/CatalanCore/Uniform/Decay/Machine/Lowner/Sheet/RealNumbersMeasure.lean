module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealCanonicalNodes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealMeasureRemainder
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Partition

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open scoped NNReal ENNReal ComplexConjugate

noncomputable def numbersRealTotal {D : ClassDRationalDesign} (n : Numbers D) : Measure ℂ :=
  pieceMeasure n.gaps+Banded.bandsMeasure n.physicalPhase n.bands

/-- The finite density partition and N3 imply actual measure domination. -/
theorem numbersNodes_le {D : ClassDRationalDesign} (n : Numbers D) :
    D.nodeMeasure ≤ numbersRealTotal n := by
  rw [n.toNumbersAlgebra.nodes]
  change realNodeMeasure n.data.e ≤ numbersRealTotal n
  rw [realNodeMeasure_eq_axis,numbersRealTotal,pieceMeasure_eq_axis,
    bandsMeasure_eq_axis n.physicalPhase_measurable,
    ←axisMeasure_add (piecesDensity_measurable n.gaps)]
  apply axisMeasure_mono
  filter_upwards [(Band.densityCuts n.data n.J).countable_toSet.ae_notMem volume] with x hcut
  by_cases hn : Band.nodeDensity n.data.e x=0
  · simp only [hn,Real.toNNReal_zero]
    exact bot_le
  · have hpartition := n.density_partition (nodeDensity_ne_zero_cases hn) hcut
    have hnonneg := n.density_nonnegative x
    have hreal : (Real.toNNReal (Band.nodeDensity n.data.e x) : ℝ) ≤
        ((piecesDensity n.gaps x+bandsDensity n.physicalPhase n.bands x : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add,piecesDensity_coe _ (fun p hp => (n.gaps_valid p hp).1),
        bandsDensity_coe _ _ (fun B hB y hy => (n.bands_valid B hB).2.2 y hy),
        Real.coe_toNNReal _ (nodeDensity_nonneg _ _)]
      linarith
    exact_mod_cast hreal

noncomputable def numbersRealCharge {D : ClassDRationalDesign} (n : Numbers D) : Measure ℂ :=
  realRemainder (numbersRealTotal n) D.nodeMeasure

 theorem numbersRealCharge_decomposition {D : ClassDRationalDesign} (n : Numbers D) :
    numbersRealCharge n+D.nodeMeasure = pieceMeasure n.gaps+Banded.bandsMeasure n.physicalPhase n.bands := by
  obtain ⟨b,A,hb⟩ := SolvesAux.nodes_ball D
  haveI := SolvesAux.finite_of_ball hb
  exact realRemainder_decomposition (numbersNodes_le n)

 theorem numbersRealTotal_real {D : ClassDRationalDesign} (n : Numbers D) :
    ∀ᵐ z ∂numbersRealTotal n, z.im=0 :=
  ae_add_measure_iff.mpr ⟨SolvesAux.list_piece_real _,coverBands_real _ _⟩

 theorem numbersRealCharge_real {D : ClassDRationalDesign} (n : Numbers D) :
    ∀ᵐ z ∂numbersRealCharge n, z.im=0 := realRemainder_real (numbersRealTotal_real n)

 theorem numbersRealCharge_symmetric {D : ClassDRationalDesign} (n : Numbers D) :
    (numbersRealCharge n).map conj=numbersRealCharge n := realRemainder_symmetric (numbersRealTotal_real n)

 theorem numbersRealTotal_ball {D : ClassDRationalDesign} (n : Numbers D) :
    ∃ b A : ℝ, BallMajA (numbersRealTotal n) b A 1 := by
  obtain ⟨b,A,hb⟩ := SolvesAux.list_piece_ball n.gaps (fun p hp => (n.gaps_valid p hp).1)
  obtain ⟨c,C,hc⟩ := coverBands_ball n.physicalPhase n.bands (fun B hB => (n.bands_valid B hB).2.1)
  exact ⟨max b c,A+C,BallArcAux.add (BallArcAux.enlarge hb (le_max_left _ _) le_rfl)
    (BallArcAux.enlarge hc (le_max_right _ _) le_rfl)⟩

 theorem numbersRealCharge_ball {D : ClassDRationalDesign} (n : Numbers D) :
    ∃ b A : ℝ, BallMajA (numbersRealCharge n) b A 1 := by
  obtain ⟨b,A,hb⟩ := numbersRealTotal_ball n
  exact ⟨b,A,realRemainder_ball hb⟩

 theorem numbersRealCharge_carrier {D : ClassDRationalDesign} (n : Numbers D) {K : Set ℂ}
    (h : ∀ᵐ z ∂numbersRealTotal n, z ∈ K) : ∀ᵐ z ∂numbersRealCharge n, z ∈ K :=
  realRemainder_carrier h

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersNodes_le
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersRealCharge_decomposition
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersRealCharge_ball
