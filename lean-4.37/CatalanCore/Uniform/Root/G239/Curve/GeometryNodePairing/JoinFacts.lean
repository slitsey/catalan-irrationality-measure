module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathBounds
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathGeometry
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinCheck
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.UniformRoot
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set CatalanMeasure.Parametric PeriodSigns Arithmetic
open PeriodSigns.Arithmetic PeriodSigns.Arithmetic.Unit
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem join_scale_positive : 0<unitScale := by norm_num [unitScale]

theorem join_normalized_rep : NormalizedRep CatalanCore.GNV.g239 unitBases 1024 unitNormalized := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply (curveRealizes_constant _ _ _ _).congr <;>
    intro s hs <;> norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',
      AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]

theorem join_path_rep : PathRepFor unitBases 1024 joinPathCoefficients
    ((1+5*I)/4) (1/4) ((1+2*I)/64) := by
  refine ⟨?_,?_,?_⟩ <;> apply (curveRealizes_constant _ _ _ _).congr <;>
    intro s hs <;> norm_num [joinPathCoefficients,Powers.value,GaussianInt.toComplex_def',unitBases] <;> ring

theorem join_coordinates_close (i : Fin 4) :
    |(joinCoordinates.getD i.val 0:ℝ)/(unitScale:ℝ)-
      (CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitCentre[i.val]!:ℝ)/(unitScale:ℝ)|≤1/10000000000000000 := by
  fin_cases i <;> norm_num [joinCoordinates,CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitCentre,unitScale]

theorem family_coefficients_centre_bound (t : NodeParameter) (i : Fin 4) :
    |(familyData t).v i-(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitCentre[i.val]!:ℝ)/(unitScale:ℝ)|≤
      5*(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyDelta:ℝ)/(unitScale:ℝ) := by
  let j : Fin 8 := ⟨i.val,by omega⟩
  have he : CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyCoordinate t j=(familyData t).v i := by fin_cases i <;> rfl
  have hi : (CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.loopIndex j).val=i.val := by fin_cases i <;> rfl
  have hscale : CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitScale=unitScale := by rfl
  have hh := CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyCoordinate_bound t j
  rw [he] at hh
  simp only [CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.boxCentre,hi,hscale] at hh
  apply hh.trans
  unfold CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.boxRadius
  rw [hscale]
  split_ifs
  · have hs : (0:ℝ)<unitScale := by exact_mod_cast join_scale_positive
    have hd : (0:ℝ)≤CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyDelta := by exact_mod_cast CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyDelta_pos.le
    exact div_le_div_of_nonneg_right (by nlinarith) hs.le
  · exact le_rfl

theorem join_family_coefficients (t : NodeParameter) :
    ∀ i : Fin 4, |(familyData t).v i-
      (coefficientCandidate CatalanCore.GNV.g239 unitScale joinCoordinates).v i|≤3/100000000 := by
  intro i
  have hb := family_coefficients_centre_bound t i
  have hc := join_coordinates_close i
  change |(familyData t).v i-(joinCoordinates.getD i.val 0:ℝ)/(unitScale:ℝ)|≤_
  calc
    _≤|(familyData t).v i-(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitCentre[i.val]!:ℝ)/(unitScale:ℝ)|+
      |(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitCentre[i.val]!:ℝ)/(unitScale:ℝ)-(joinCoordinates.getD i.val 0:ℝ)/(unitScale:ℝ)| := abs_sub_le _ _ _
    _≤5*(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyDelta:ℝ)/(unitScale:ℝ)+1/10000000000000000 :=
      add_le_add hb (by simpa only [abs_sub_comm] using hc)
    _≤_ := by norm_num [CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.familyDelta,CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.unitScale,unitScale]

theorem exists_join_root (t : NodeParameter) :
    ∃ f : unitInterval → ℂ, Continuous f ∧
      (∀ s : unitInterval, (familyData t).G (f s) (joinPath s)=0) ∧
      (∀ s : unitInterval, ‖f s-seedTime unitScale joinApproximation s‖<1/10000) ∧
      (∀ (s : unitInterval) (z : ℂ), (familyData t).G z (joinPath s)=0 →
        ‖z-seedTime unitScale joinApproximation s‖≤1/10000 → z=f s) := by
  have hh : unitCheck unitBases 1024 unitNormalized joinCoordinates joinPathCoefficients
      joinApproximation joinInverse unitThresholds=true ∧
      joinApproximation.integerMass≤3*unitScale ∧ joinInverse.integerMass≤3*unitScale := by
    simpa only [joinRootCheck,Bool.and_eq_true,decide_eq_true_eq] using joinRoot_checked
  have hv := unitCheck_spec unitBases 1024 unitNormalized joinCoordinates joinPathCoefficients
    joinApproximation joinInverse unitThresholds hh.1
  have hq := root_path_checked_bounds unitBases 1024 unitScale (by decide) (by decide) (by decide)
    join_scale_positive rfl rfl (by norm_num) unitNormalized joinCoordinates joinPathCoefficients
    ((1+5*I)/4) (1/4) ((1+2*I)/64) joinApproximation joinInverse rfl rfl
    join_normalized_rep join_path_rep unitThresholds hh.1
  apply uniform_path_root unitBases rfl (familyData t)
    (coefficientCandidate CatalanCore.GNV.g239 unitScale joinCoordinates)
    ((1+5*I)/4) (1/4) ((1+2*I)/64) (seedTime unitScale joinApproximation) (seedTime unitScale joinInverse)
    (seedTime_continuous _ _) (seedTime_continuous _ _) (join_family_coefficients t)
    (by norm_num [AlgebraicData.a3,CatalanCore.GNV.g239])
    (by norm_num [AlgebraicData.beta,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239])
  · exact fun s hs => joinPath_norm hs
  · exact fun s hs => seedTime_norm_bound unitBases 1024 unitScale rfl rfl join_scale_positive
      joinApproximation rfl (by norm_num) hv.1 hh.2.1 hs
  · exact fun s hs => seedTime_norm_bound unitBases 1024 unitScale rfl rfl join_scale_positive
      joinInverse rfl (by norm_num) hv.2.1 hh.2.2 hs
  · simpa only [unitThresholds,Nat.cast_one,Nat.cast_ofNat,div_one] using hq
#print axioms join_coordinates_close
#print axioms exists_join_root
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
