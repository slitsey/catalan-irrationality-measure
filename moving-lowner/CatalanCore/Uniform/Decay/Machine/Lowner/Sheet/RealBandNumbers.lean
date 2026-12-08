module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealBandLeg
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealNumbersMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex MeasureTheory
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes

 theorem numbersBand_strict {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.intervals) : iv.1 < iv.2 := by
  rcases n.interval_format hi with ⟨hb,rfl⟩ | ⟨hb,rfl⟩
  · exact n.old_simple hb
  · exact n.probe_open hb

noncomputable def numbersBandBlock {D : ClassDRationalDesign} (n : Numbers D) (iv : ℝ × ℝ) : Energy.BandBlock :=
  ⟨iv.1,iv.2,1+2*Band.nodeDensity n.data.e iv.1,n.physicalU iv.1⟩
 theorem numbersBandBlock_mem {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.intervals) : numbersBandBlock n iv∈n.bands := List.mem_map.mpr ⟨iv,hi,rfl⟩
noncomputable def numbersBandLeg {D : ClassDRationalDesign} (n : Numbers D) (iv : ℝ × ℝ)
    (hi : iv∈n.intervals) : RealDensityLeg iv.1 iv.2 (numbersBand_strict n hi)
      (Band.rawDensity n.data n.toNumbersAlgebra.phase 1 (Band.bandFactor n.J iv)) :=
  Classical.choice (exists_bandDensityLeg n.toNumbersAlgebra.certificate n.admissible
    n.endpoints_uncharged n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 hi
    (numbersBand_strict n hi) 1 (Band.bandFactor n.J iv))

 theorem numbersBand_transform {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hi : iv∈n.intervals) {z : ℂ} (hz : z∉Complex.ofReal '' Icc iv.1 iv.2) :
    legTransform (numbersBandLeg n iv hi).leg (numbersBandLeg n iv hi).density z=
      cauchyTransform (Banded.bandMeasure n.physicalPhase (numbersBandBlock n iv)) z-
      cauchyTransform (intervalPieceMeasure ⟨2*Band.nodeDensity n.data.e iv.1,iv.1,iv.2⟩) z := by
  let B := numbersBandBlock n iv
  let v := 2*Band.nodeDensity n.data.e iv.1
  have hv : 0≤v := mul_nonneg (by norm_num) (nodeDensity_nonneg _ _)
  have hb := n.bands_valid B (numbersBandBlock_mem n hi)
  obtain ⟨b,A,hball⟩ := coverBand_ball B hb.2.1
  haveI := SolvesAux.finite_of_ball hball
  haveI := SolvesAux.finite_of_ball (SolvesAux.interval_piece_ball (⟨v,iv.1,iv.2⟩ : Piece) hv)
  haveI : IsFiniteMeasure (realDensityMeasure (fun x => Real.toNNReal (B.base-n.physicalPhase x)) iv.1 iv.2) := by
    change IsFiniteMeasure (Banded.bandMeasure n.physicalPhase B); infer_instance
  haveI : IsFiniteMeasure (realDensityMeasure (fun _ => Real.toNNReal v) iv.1 iv.2) := by
    rw [←intervalPiece_eq_realDensityMeasure (⟨v,iv.1,iv.2⟩ : Piece)]; infer_instance
  have hf : Measurable (fun x => Real.toNNReal (B.base-n.physicalPhase x)) :=
    (measurable_const.sub n.physicalPhase_measurable).real_toNNReal
  rw [(numbersBandLeg n iv hi).transform,bandMeasure_eq_realDensityMeasure,
    intervalPiece_eq_realDensityMeasure]
  change (∫ x in iv.1..iv.2, (Band.rawDensity n.data n.toNumbersAlgebra.phase 1 (Band.bandFactor n.J iv) x : ℂ)/(z-(x : ℂ))) =
    cauchyTransform (realDensityMeasure (fun x => Real.toNNReal (B.base-n.physicalPhase x)) iv.1 iv.2) z -
    cauchyTransform (realDensityMeasure (fun _ => Real.toNNReal v) iv.1 iv.2) z
  rw [realDensityMeasure_cauchy hf (numbersBand_strict n hi).le,
    realDensityMeasure_cauchy measurable_const (numbersBand_strict n hi).le,
    ←intervalIntegral.integral_sub (realDensity_intervalIntegrable hf (numbersBand_strict n hi).le hz)
      (realDensity_intervalIntegrable measurable_const (numbersBand_strict n hi).le hz)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (numbersBand_strict n hi).le] at hx
  dsimp only
  rw [Real.coe_toNNReal _ (hb.2.2 x hx),Real.coe_toNNReal _ hv,
    n.physicalPhase_on_band hi hx]
  simp only [Complex.real_smul,Band.rawDensity,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
  dsimp only [B,numbersBandBlock,v]
  push_cast
  ring
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersBandLeg
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.numbersBand_transform
