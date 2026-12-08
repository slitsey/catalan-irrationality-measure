module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Real
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGap
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealBandJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryCarrier
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryNodes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometrySums
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Complex Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open LownerSheet
 theorem interval_not_gap {D : ClassDRationalDesign} (n : Numbers D) {iv : ℝ × ℝ}
    (hb : iv∈n.intervals) : iv∉n.gapPairs := by
  intro hi
  rcases (n.gap_pair_properties hi).2.2 iv hb with hh|hh <;> linarith [(n.gap_pair_properties hi).1]
noncomputable def intervalLeg {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) : AnalyticLeg := by
  classical
  exact if hi : iv.val∈n.gapPairs then realSmoothLeg iv.val.1 iv.val.2 (n.gap_pair_properties hi).1
    else (numbersBandLeg n iv.val ((numbersInterval_mem n).mp iv.property |>.resolve_left hi)).leg
noncomputable def intervalDensity {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) : ℂ → ℂ := by
  classical
  exact if hi : iv.val∈n.gapPairs then realGapDensity iv.val.1 iv.val.2 (numbersGapSignedWeight n iv.val)
    else (numbersBandLeg n iv.val ((numbersInterval_mem n).mp iv.property |>.resolve_left hi)).density
noncomputable def intervalTotal {D : ClassDRationalDesign} (n : Numbers D) (iv : ℝ × ℝ) : Measure ℂ := by
  classical
  exact if iv∈n.gapPairs then intervalPieceMeasure ⟨n.gapWeight iv,iv.1,iv.2⟩
    else bandMeasure n.physicalPhase (numbersBandBlock n iv)
noncomputable def intervalNodes {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) : Measure ℂ :=
  intervalPieceMeasure ⟨2*intervalNodeValue n iv,iv.val.1,iv.val.2⟩
 theorem intervalLeg_gamma {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    (intervalLeg n iv).γ=realParameter iv.val.1 iv.val.2 := by
  classical
  unfold intervalLeg
  split_ifs <;> rfl
 theorem intervalDensity_hol {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    DifferentiableOn ℂ (intervalDensity n iv) (intervalLeg n iv).W := by
  classical
  unfold intervalDensity intervalLeg
  split_ifs with hi
  · exact (realGapDensity_hol _ _ _).differentiableOn
  · exact (numbersBandLeg n iv.val _).density_hol
 theorem intervalLeg_strict {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) : iv.val.1 < iv.val.2 := by
  rcases (numbersInterval_mem n).mp iv.property with hi|hi
  · exact (n.gap_pair_properties hi).1
  · exact numbersBand_strict n hi
 theorem intervalLeg_range {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    (intervalLeg n iv).range=Complex.ofReal '' Icc iv.val.1 iv.val.2 := by
  have he : (intervalLeg n iv).range=(realSmoothLeg iv.val.1 iv.val.2 (intervalLeg_strict n iv)).range := by
    unfold AnalyticLeg.range
    rw [intervalLeg_gamma]
    rfl
  rw [he,realSmoothLeg_range]
 theorem intervalLeg_arc {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) {z : ℂ}
    (hz : z∈(intervalLeg n iv).arc) : z.im=0 ∧ z.re∈Ioo iv.val.1 iv.val.2 := by
  have hh : z∈(realSmoothLeg iv.val.1 iv.val.2 (intervalLeg_strict n iv)).arc := by
    unfold AnalyticLeg.arc at hz ⊢
    rw [intervalLeg_gamma] at hz
    exact hz
  exact realSmoothLeg_arc_real _ _ _ hh
 theorem intervalLeg_jump {D : ClassDRationalDesign} (n : Numbers D) (P : PairData n)
    (iv : numbersIntervalSet n) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    GJump (intervalLeg n iv) (intervalDensity n iv) P.field t := by
  classical
  unfold intervalLeg intervalDensity
  split_ifs with hi
  · exact numbersGap_jump n P.leg P.tip P.junction P.upper hi ht
  · exact numbersBand_jump n P.leg P.tip P.junction P.upper _ ht
 theorem intervalLeg_transform {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n)
    {z : ℂ} (hz : z∉Complex.ofReal '' Icc iv.val.1 iv.val.2) :
    legTransform (intervalLeg n iv) (intervalDensity n iv) z=
      cauchyTransform (intervalTotal n iv.val) z-cauchyTransform (intervalNodes n iv) z := by
  classical
  unfold intervalLeg intervalDensity intervalTotal
  split_ifs with hi
  · exact numbersGap_transform n hi hz
  · have hb := (numbersInterval_mem n).mp iv.property |>.resolve_left hi
    have hmid : (iv.val.1+iv.val.2)/2∈Icc iv.val.1 iv.val.2 := by
      constructor <;> linarith [(numbersBand_strict n hb)]
    have hn := n.toNumbersAlgebra.certificate.nodeDensity_constant n.admissible n.endpoints_uncharged hb hmid
    have he : intervalNodeValue n iv=Band.nodeDensity n.data.e iv.val.1 := hn
    simpa only [intervalNodes,he] using numbersBand_transform n hb hz
#print axioms intervalLeg_jump
#print axioms intervalLeg_transform
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root

