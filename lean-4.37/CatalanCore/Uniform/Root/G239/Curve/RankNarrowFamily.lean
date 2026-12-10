module
public import CatalanCore.Uniform.Root.G239.Curve.RankNarrowBinding
public import CatalanCore.Uniform.Root.G239.Curve.FamilyGeometrySigns
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open AlgebraicData
theorem family_narrow_sign0 (t : NodeParameter) : 0 < (familyData t).branchDiscriminant (-5620560316725/1099511627777 : ℝ) := by
  have hh := rankNarrow000_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [rankNarrow000_physical] at hh
  change 0 < (rankNarrow000Denominator : ℝ)*(familyData t).branchDiscriminant (-5620560316725/1099511627777 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [rankNarrow000Denominator] : (0 : ℝ) < (rankNarrow000Denominator : ℝ))).mp hh
theorem family_narrow_sign1 (t : NodeParameter) : (familyData t).branchDiscriminant (-5620558117701/1099511627777 : ℝ) < 0 := by
  have hh := rankNarrow001_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [rankNarrow001_physical] at hh
  change (rankNarrow001Denominator : ℝ)*(familyData t).branchDiscriminant (-5620558117701/1099511627777 : ℝ) < 0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [rankNarrow001Denominator] : (0 : ℝ) < (rankNarrow001Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem family_narrow_sign2 (t : NodeParameter) : (familyData t).branchDiscriminant (-548339789533/1099511627777 : ℝ) < 0 := by
  have hh := rankNarrow002_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [rankNarrow002_physical] at hh
  change (rankNarrow002Denominator : ℝ)*(familyData t).branchDiscriminant (-548339789533/1099511627777 : ℝ) < 0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [rankNarrow002Denominator] : (0 : ℝ) < (rankNarrow002Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem family_narrow_sign3 (t : NodeParameter) : 0 < (familyData t).branchDiscriminant (-548337590509/1099511627777 : ℝ) := by
  have hh := rankNarrow003_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [rankNarrow003_physical] at hh
  change 0 < (rankNarrow003Denominator : ℝ)*(familyData t).branchDiscriminant (-548337590509/1099511627777 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [rankNarrow003Denominator] : (0 : ℝ) < (rankNarrow003Denominator : ℝ))).mp hh
theorem family_narrow_sign4 (t : NodeParameter) : (familyData t).branchDiscriminant (5782392762971/1099511627777 : ℝ) < 0 := by
  have hh := rankNarrow004_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [rankNarrow004_physical] at hh
  change (rankNarrow004Denominator : ℝ)*(familyData t).branchDiscriminant (5782392762971/1099511627777 : ℝ) < 0 at hh
  exact (mul_lt_mul_iff_left₀ (by norm_num [rankNarrow004Denominator] : (0 : ℝ) < (rankNarrow004Denominator : ℝ))).mp (by simpa [mul_comm] using hh)
theorem family_narrow_sign5 (t : NodeParameter) : 0 < (familyData t).branchDiscriminant (5782394961995/1099511627777 : ℝ) := by
  have hh := rankNarrow005_boxSign (familyData t).v
    geometryCentre_bound (geometryLine_bound _ (familyGeometry_deviation t)) (familyGeometry_deviation t)
  rw [rankNarrow005_physical] at hh
  change 0 < (rankNarrow005Denominator : ℝ)*(familyData t).branchDiscriminant (5782394961995/1099511627777 : ℝ) at hh
  exact (mul_pos_iff_of_pos_left (by norm_num [rankNarrow005Denominator] : (0 : ℝ) < (rankNarrow005Denominator : ℝ))).mp hh
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
