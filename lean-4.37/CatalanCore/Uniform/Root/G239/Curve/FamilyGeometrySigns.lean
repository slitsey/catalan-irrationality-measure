module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryAllBinding
public import CatalanCore.Uniform.Root.G239.Curve.GeometryBox
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option Elab.async false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData

theorem familyGeometry_deviation (t : NodeParameter) (j : Fin 4) :
    |(familyData t).v j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ)) := by
  have hx : nodeFamily t∈nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := geometryPacked_deviation t.val (nodeFamily t) t.property hx j
  fin_cases j <;> simpa [familyData,dataOfCoordinates,geometryNodeIndex] using hh

theorem familyGeometrySign000 (t : NodeParameter) : 0<(familyData t).branchDiscriminant (-5360325/1048577 : ℝ) := by
  have hh := geometrySign000_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign000_physical] at hh
  change 0<(geometrySign000Denominator : ℝ)*(familyData t).branchDiscriminant (-5360325/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign000Denominator] : (0 : ℝ)<(geometrySign000Denominator : ℝ))).mp hh
theorem familyGeometrySign001 (t : NodeParameter) : (familyData t).branchDiscriminant (-5359277/1048577 : ℝ)<0 := by
  have hh := geometrySign001_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign001_physical] at hh
  change (geometrySign001Denominator : ℝ)*(familyData t).branchDiscriminant (-5359277/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign001Denominator] : (0 : ℝ)<(geometrySign001Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign002 (t : NodeParameter) : (familyData t).branchDiscriminant (-523237/1048577 : ℝ)<0 := by
  have hh := geometrySign002_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign002_physical] at hh
  change (geometrySign002Denominator : ℝ)*(familyData t).branchDiscriminant (-523237/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign002Denominator] : (0 : ℝ)<(geometrySign002Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign003 (t : NodeParameter) : 0<(familyData t).branchDiscriminant (-30717/61681 : ℝ) := by
  have hh := geometrySign003_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign003_physical] at hh
  change 0<(geometrySign003Denominator : ℝ)*(familyData t).branchDiscriminant (-30717/61681 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign003Denominator] : (0 : ℝ)<(geometrySign003Denominator : ℝ))).mp hh
theorem familyGeometrySign004 (t : NodeParameter) : 0<(familyData t).branchDiscriminant (6499/1048577 : ℝ) := by
  have hh := geometrySign004_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign004_physical] at hh
  change 0<(geometrySign004Denominator : ℝ)*(familyData t).branchDiscriminant (6499/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign004Denominator] : (0 : ℝ)<(geometrySign004Denominator : ℝ))).mp hh
theorem familyGeometrySign005 (t : NodeParameter) : (familyData t).branchDiscriminant (6523/1048577 : ℝ)<0 := by
  have hh := geometrySign005_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign005_physical] at hh
  change (geometrySign005Denominator : ℝ)*(familyData t).branchDiscriminant (6523/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign005Denominator] : (0 : ℝ)<(geometrySign005Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign006 (t : NodeParameter) : (familyData t).branchDiscriminant (1048515/1048577 : ℝ)<0 := by
  have hh := geometrySign006_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign006_physical] at hh
  change (geometrySign006Denominator : ℝ)*(familyData t).branchDiscriminant (1048515/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign006Denominator] : (0 : ℝ)<(geometrySign006Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign007 (t : NodeParameter) : 0<(familyData t).branchDiscriminant (1048539/1048577 : ℝ) := by
  have hh := geometrySign007_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign007_physical] at hh
  change 0<(geometrySign007Denominator : ℝ)*(familyData t).branchDiscriminant (1048539/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign007Denominator] : (0 : ℝ)<(geometrySign007Denominator : ℝ))).mp hh
theorem familyGeometrySign008 (t : NodeParameter) : 0<(familyData t).branchDiscriminant (61683/61681 : ℝ) := by
  have hh := geometrySign008_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign008_physical] at hh
  change 0<(geometrySign008Denominator : ℝ)*(familyData t).branchDiscriminant (61683/61681 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign008Denominator] : (0 : ℝ)<(geometrySign008Denominator : ℝ))).mp hh
theorem familyGeometrySign009 (t : NodeParameter) : (familyData t).branchDiscriminant (1048627/1048577 : ℝ)<0 := by
  have hh := geometrySign009_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign009_physical] at hh
  change (geometrySign009Denominator : ℝ)*(familyData t).branchDiscriminant (1048627/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign009Denominator] : (0 : ℝ)<(geometrySign009Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign010 (t : NodeParameter) : (familyData t).branchDiscriminant (5513419/1048577 : ℝ)<0 := by
  have hh := geometrySign010_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign010_physical] at hh
  change (geometrySign010Denominator : ℝ)*(familyData t).branchDiscriminant (5513419/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign010Denominator] : (0 : ℝ)<(geometrySign010Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign011 (t : NodeParameter) : 0<(familyData t).branchDiscriminant (5515515/1048577 : ℝ) := by
  have hh := geometrySign011_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign011_physical] at hh
  change 0<(geometrySign011Denominator : ℝ)*(familyData t).branchDiscriminant (5515515/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign011Denominator] : (0 : ℝ)<(geometrySign011Denominator : ℝ))).mp hh
theorem familyGeometrySign012 (t : NodeParameter) : 0<(familyData t).sturmA (-6291461/1048577 : ℝ) := by
  have hh := geometrySign012_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign012_physical] at hh
  change 0<(geometrySign012Denominator : ℝ)*(familyData t).sturmA (-6291461/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign012Denominator] : (0 : ℝ)<(geometrySign012Denominator : ℝ))).mp hh
theorem familyGeometrySign013 (t : NodeParameter) : 0<(familyData t).sturmD (-6291461/1048577 : ℝ) := by
  have hh := geometrySign013_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign013_physical] at hh
  change 0<(geometrySign013Denominator : ℝ)*(familyData t).sturmD (-6291461/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign013Denominator] : (0 : ℝ)<(geometrySign013Denominator : ℝ))).mp hh
theorem familyGeometrySign014 (t : NodeParameter) : 0<(familyData t).monicDiscriminant (-6291461/1048577 : ℝ) := by
  have hh := geometryUnit_positive (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometryUnit_physical] at hh
  change 0<(geometryUnitDenominator : ℝ)*(familyData t).monicDiscriminant (-6291461/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometryUnitDenominator] : (0 : ℝ)<(geometryUnitDenominator : ℝ))).mp hh
theorem familyGeometrySign015 (t : NodeParameter) : 0<(familyData t).sturmA (-2097157/1048577 : ℝ) := by
  have hh := geometrySign015_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign015_physical] at hh
  change 0<(geometrySign015Denominator : ℝ)*(familyData t).sturmA (-2097157/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign015Denominator] : (0 : ℝ)<(geometrySign015Denominator : ℝ))).mp hh
theorem familyGeometrySign016 (t : NodeParameter) : (familyData t).sturmD (-2097157/1048577 : ℝ)<0 := by
  have hh := geometrySign016_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign016_physical] at hh
  change (geometrySign016Denominator : ℝ)*(familyData t).sturmD (-2097157/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign016Denominator] : (0 : ℝ)<(geometrySign016Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign017 (t : NodeParameter) : (familyData t).monicDiscriminant (-2097157/1048577 : ℝ)<0 := by
  have hh := geometrySign017_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign017_physical] at hh
  change (geometrySign017Denominator : ℝ)*(familyData t).monicDiscriminant (-2097157/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign017Denominator] : (0 : ℝ)<(geometrySign017Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign018 (t : NodeParameter) : 0<(familyData t).sturmA (-786429/1048577 : ℝ) := by
  have hh := geometrySign018_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign018_physical] at hh
  change 0<(geometrySign018Denominator : ℝ)*(familyData t).sturmA (-786429/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign018Denominator] : (0 : ℝ)<(geometrySign018Denominator : ℝ))).mp hh
theorem familyGeometrySign019 (t : NodeParameter) : 0<(familyData t).sturmD (-786429/1048577 : ℝ) := by
  have hh := geometrySign019_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign019_physical] at hh
  change 0<(geometrySign019Denominator : ℝ)*(familyData t).sturmD (-786429/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign019Denominator] : (0 : ℝ)<(geometrySign019Denominator : ℝ))).mp hh
theorem familyGeometrySign020 (t : NodeParameter) : 0<(familyData t).monicDiscriminant (-786429/1048577 : ℝ) := by
  have hh := geometrySign020_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign020_physical] at hh
  change 0<(geometrySign020Denominator : ℝ)*(familyData t).monicDiscriminant (-786429/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign020Denominator] : (0 : ℝ)<(geometrySign020Denominator : ℝ))).mp hh
theorem familyGeometrySign021 (t : NodeParameter) : 0<(familyData t).sturmA (-262141/1048577 : ℝ) := by
  have hh := geometrySign021_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign021_physical] at hh
  change 0<(geometrySign021Denominator : ℝ)*(familyData t).sturmA (-262141/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign021Denominator] : (0 : ℝ)<(geometrySign021Denominator : ℝ))).mp hh
theorem familyGeometrySign022 (t : NodeParameter) : 0<(familyData t).sturmD (-262141/1048577 : ℝ) := by
  have hh := geometrySign022_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign022_physical] at hh
  change 0<(geometrySign022Denominator : ℝ)*(familyData t).sturmD (-262141/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign022Denominator] : (0 : ℝ)<(geometrySign022Denominator : ℝ))).mp hh
theorem familyGeometrySign023 (t : NodeParameter) : (familyData t).monicDiscriminant (-262141/1048577 : ℝ)<0 := by
  have hh := geometrySign023_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign023_physical] at hh
  change (geometrySign023Denominator : ℝ)*(familyData t).monicDiscriminant (-262141/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign023Denominator] : (0 : ℝ)<(geometrySign023Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign024 (t : NodeParameter) : 0<(familyData t).sturmA (3147/1048577 : ℝ) := by
  have hh := geometrySign024_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign024_physical] at hh
  change 0<(geometrySign024Denominator : ℝ)*(familyData t).sturmA (3147/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign024Denominator] : (0 : ℝ)<(geometrySign024Denominator : ℝ))).mp hh
theorem familyGeometrySign025 (t : NodeParameter) : 0<(familyData t).sturmD (3147/1048577 : ℝ) := by
  have hh := geometrySign025_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign025_physical] at hh
  change 0<(geometrySign025Denominator : ℝ)*(familyData t).sturmD (3147/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign025Denominator] : (0 : ℝ)<(geometrySign025Denominator : ℝ))).mp hh
theorem familyGeometrySign026 (t : NodeParameter) : (familyData t).monicDiscriminant (3147/1048577 : ℝ)<0 := by
  have hh := geometrySign026_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign026_physical] at hh
  change (geometrySign026Denominator : ℝ)*(familyData t).monicDiscriminant (3147/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign026Denominator] : (0 : ℝ)<(geometrySign026Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign027 (t : NodeParameter) : 0<(familyData t).sturmA (524291/1048577 : ℝ) := by
  have hh := geometrySign027_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign027_physical] at hh
  change 0<(geometrySign027Denominator : ℝ)*(familyData t).sturmA (524291/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign027Denominator] : (0 : ℝ)<(geometrySign027Denominator : ℝ))).mp hh
theorem familyGeometrySign028 (t : NodeParameter) : (familyData t).sturmD (524291/1048577 : ℝ)<0 := by
  have hh := geometrySign028_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign028_physical] at hh
  change (geometrySign028Denominator : ℝ)*(familyData t).sturmD (524291/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign028Denominator] : (0 : ℝ)<(geometrySign028Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign029 (t : NodeParameter) : 0<(familyData t).monicDiscriminant (524291/1048577 : ℝ) := by
  have hh := geometrySign029_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign029_physical] at hh
  change 0<(geometrySign029Denominator : ℝ)*(familyData t).monicDiscriminant (524291/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign029Denominator] : (0 : ℝ)<(geometrySign029Denominator : ℝ))).mp hh
theorem familyGeometrySign030 (t : NodeParameter) : 0<(familyData t).sturmA (943723/1048577 : ℝ) := by
  have hh := geometrySign030_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign030_physical] at hh
  change 0<(geometrySign030Denominator : ℝ)*(familyData t).sturmA (943723/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign030Denominator] : (0 : ℝ)<(geometrySign030Denominator : ℝ))).mp hh
theorem familyGeometrySign031 (t : NodeParameter) : (familyData t).sturmD (943723/1048577 : ℝ)<0 := by
  have hh := geometrySign031_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign031_physical] at hh
  change (geometrySign031Denominator : ℝ)*(familyData t).sturmD (943723/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign031Denominator] : (0 : ℝ)<(geometrySign031Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign032 (t : NodeParameter) : 0<(familyData t).monicDiscriminant (943723/1048577 : ℝ) := by
  have hh := geometrySign032_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign032_physical] at hh
  change 0<(geometrySign032Denominator : ℝ)*(familyData t).monicDiscriminant (943723/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign032Denominator] : (0 : ℝ)<(geometrySign032Denominator : ℝ))).mp hh
theorem familyGeometrySign033 (t : NodeParameter) : 0<(familyData t).sturmA (1048555/1048577 : ℝ) := by
  have hh := geometrySign033_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign033_physical] at hh
  change 0<(geometrySign033Denominator : ℝ)*(familyData t).sturmA (1048555/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign033Denominator] : (0 : ℝ)<(geometrySign033Denominator : ℝ))).mp hh
theorem familyGeometrySign034 (t : NodeParameter) : 0<(familyData t).sturmD (1048555/1048577 : ℝ) := by
  have hh := geometrySign034_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign034_physical] at hh
  change 0<(geometrySign034Denominator : ℝ)*(familyData t).sturmD (1048555/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign034Denominator] : (0 : ℝ)<(geometrySign034Denominator : ℝ))).mp hh
theorem familyGeometrySign035 (t : NodeParameter) : (familyData t).monicDiscriminant (1048555/1048577 : ℝ)<0 := by
  have hh := geometrySign035_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign035_physical] at hh
  change (geometrySign035Denominator : ℝ)*(familyData t).monicDiscriminant (1048555/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign035Denominator] : (0 : ℝ)<(geometrySign035Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign036 (t : NodeParameter) : 0<(familyData t).sturmA (1048587/1048577 : ℝ) := by
  have hh := geometrySign036_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign036_physical] at hh
  change 0<(geometrySign036Denominator : ℝ)*(familyData t).sturmA (1048587/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign036Denominator] : (0 : ℝ)<(geometrySign036Denominator : ℝ))).mp hh
theorem familyGeometrySign037 (t : NodeParameter) : 0<(familyData t).sturmD (1048587/1048577 : ℝ) := by
  have hh := geometrySign037_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign037_physical] at hh
  change 0<(geometrySign037Denominator : ℝ)*(familyData t).sturmD (1048587/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign037Denominator] : (0 : ℝ)<(geometrySign037Denominator : ℝ))).mp hh
theorem familyGeometrySign038 (t : NodeParameter) : 0<(familyData t).monicDiscriminant (1048587/1048577 : ℝ) := by
  have hh := geometrySign038_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign038_physical] at hh
  change 0<(geometrySign038Denominator : ℝ)*(familyData t).monicDiscriminant (1048587/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign038Denominator] : (0 : ℝ)<(geometrySign038Denominator : ℝ))).mp hh
theorem familyGeometrySign039 (t : NodeParameter) : 0<(familyData t).sturmA (2621443/1048577 : ℝ) := by
  have hh := geometrySign039_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign039_physical] at hh
  change 0<(geometrySign039Denominator : ℝ)*(familyData t).sturmA (2621443/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign039Denominator] : (0 : ℝ)<(geometrySign039Denominator : ℝ))).mp hh
theorem familyGeometrySign040 (t : NodeParameter) : (familyData t).sturmD (2621443/1048577 : ℝ)<0 := by
  have hh := geometrySign040_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign040_physical] at hh
  change (geometrySign040Denominator : ℝ)*(familyData t).sturmD (2621443/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign040Denominator] : (0 : ℝ)<(geometrySign040Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign041 (t : NodeParameter) : (familyData t).monicDiscriminant (2621443/1048577 : ℝ)<0 := by
  have hh := geometrySign041_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign041_physical] at hh
  change (geometrySign041Denominator : ℝ)*(familyData t).monicDiscriminant (2621443/1048577 : ℝ)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign041Denominator] : (0 : ℝ)<(geometrySign041Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign042 (t : NodeParameter) : 0<(familyData t).sturmA (6291459/1048577 : ℝ) := by
  have hh := geometrySign042_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign042_physical] at hh
  change 0<(geometrySign042Denominator : ℝ)*(familyData t).sturmA (6291459/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign042Denominator] : (0 : ℝ)<(geometrySign042Denominator : ℝ))).mp hh
theorem familyGeometrySign043 (t : NodeParameter) : 0<(familyData t).sturmD (6291459/1048577 : ℝ) := by
  have hh := geometrySign043_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign043_physical] at hh
  change 0<(geometrySign043Denominator : ℝ)*(familyData t).sturmD (6291459/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign043Denominator] : (0 : ℝ)<(geometrySign043Denominator : ℝ))).mp hh
theorem familyGeometrySign044 (t : NodeParameter) : 0<(familyData t).monicDiscriminant (6291459/1048577 : ℝ) := by
  have hh := geometrySign044_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign044_physical] at hh
  change 0<(geometrySign044Denominator : ℝ)*(familyData t).monicDiscriminant (6291459/1048577 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign044Denominator] : (0 : ℝ)<(geometrySign044Denominator : ℝ))).mp hh
theorem familyGeometrySign045 (t : NodeParameter) : 0<(familyData t).zeroHessian := by
  have hh := geometrySign045_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign045_physical] at hh
  change 0<(geometrySign045Denominator : ℝ)*(familyData t).zeroHessian at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign045Denominator] : (0 : ℝ)<(geometrySign045Denominator : ℝ))).mp hh
theorem familyGeometrySign046 (t : NodeParameter) : (familyData t).infinityHessian<0 := by
  have hh := geometrySign046_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign046_physical] at hh
  change (geometrySign046Denominator : ℝ)*(familyData t).infinityHessian<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign046Denominator] : (0 : ℝ)<(geometrySign046Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign047 (t : NodeParameter) : (familyData t).oneBranchDerivative<0 := by
  have hh := geometrySign047_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign047_physical] at hh
  change (geometrySign047Denominator : ℝ)*(familyData t).oneBranchDerivative<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign047Denominator] : (0 : ℝ)<(geometrySign047Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign048 (t : NodeParameter) : (familyData t).N2Real (-1)<0 := by
  have hh := geometrySign048_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign048_physical] at hh
  change (geometrySign048Denominator : ℝ)*(familyData t).N2Real (-1)<0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [geometrySign048Denominator] : (0 : ℝ)<(geometrySign048Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem familyGeometrySign049 (t : NodeParameter) : 0<(familyData t).minusOneDiscriminant := by
  have hh := geometrySign049_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [geometrySign049_physical] at hh
  change 0<(geometrySign049Denominator : ℝ)*(familyData t).minusOneDiscriminant at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [geometrySign049Denominator] : (0 : ℝ)<(geometrySign049Denominator : ℝ))).mp hh

#print axioms familyGeometrySign000
#print axioms familyGeometrySign049
end CatalanCore.Uniform.Root.G239.Curve
