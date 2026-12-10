module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.PhysicalColumns

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open AlgebraicData CatalanMeasure.Parametric CatalanCore.Uniform.Decay.CurveSign

theorem family_real_yy_bounds (t : NodeParameter) :
    let d := familyData t;
    -(44/100 : ℝ) ≤ (d.Gyy d.ya d.ca).re ∧ (d.Gyy d.ya d.ca).re ≤ -(43/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 1 4
  rw [node_real_yy_column] at hh
  change (nodeIntegerCertificate.jacobian 1 4).Contains
    ((nodeListDenominators[1]! : ℝ)*(d.Gyy d.ya d.ca).re) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_real_yt_bounds (t : NodeParameter) :
    let d := familyData t;
    -(31/100 : ℝ) ≤ (d.Gyt d.ya d.ca).re ∧ (d.Gyt d.ya d.ca).re ≤ -(29/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 1 3
  rw [node_real_yt_column] at hh
  change (nodeIntegerCertificate.jacobian 1 3).Contains
    ((nodeListDenominators[1]! : ℝ)*(d.Gyt d.ya d.ca).re) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_real_tt_bounds (t : NodeParameter) :
    let d := familyData t;
    -(54/100 : ℝ) ≤ (d.Gtt d.ya d.ca).re ∧ (d.Gtt d.ya d.ca).re ≤ -(52/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 2 3
  rw [node_real_tt_column] at hh
  change (nodeIntegerCertificate.jacobian 2 3).Contains
    ((nodeListDenominators[2]! : ℝ)*(d.Gtt d.ya d.ca).re) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_complex_yy_re_bounds (t : NodeParameter) :
    let d := familyData t;
    -(650/100 : ℝ) ≤ (d.Gyy d.yw d.w).re ∧ (d.Gyy d.yw d.w).re ≤ -(649/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 5 7
  rw [node_complex_yy_re_column] at hh
  change (nodeIntegerCertificate.jacobian 5 7).Contains
    ((nodeListDenominators[5]! : ℝ)*(d.Gyy d.yw d.w).re) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_complex_yy_im_bounds (t : NodeParameter) :
    let d := familyData t;
    (985/100 : ℝ) ≤ (d.Gyy d.yw d.w).im ∧ (d.Gyy d.yw d.w).im ≤ (986/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 6 7
  rw [node_complex_yy_im_column] at hh
  change (nodeIntegerCertificate.jacobian 6 7).Contains
    ((nodeListDenominators[6]! : ℝ)*(d.Gyy d.yw d.w).im) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_complex_yt_re_bounds (t : NodeParameter) :
    let d := familyData t;
    (659/100 : ℝ) ≤ (d.Gyt d.yw d.w).re ∧ (d.Gyt d.yw d.w).re ≤ (661/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 5 5
  rw [node_complex_yt_re_column] at hh
  change (nodeIntegerCertificate.jacobian 5 5).Contains
    ((nodeListDenominators[5]! : ℝ)*(d.Gyt d.yw d.w).re) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_complex_yt_im_bounds (t : NodeParameter) :
    let d := familyData t;
    (501/100 : ℝ) ≤ (d.Gyt d.yw d.w).im ∧ (d.Gyt d.yw d.w).im ≤ (503/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 6 5
  rw [node_complex_yt_im_column] at hh
  change (nodeIntegerCertificate.jacobian 6 5).Contains
    ((nodeListDenominators[6]! : ℝ)*(d.Gyt d.yw d.w).im) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_complex_tt_re_bounds (t : NodeParameter) :
    let d := familyData t;
    (312/100 : ℝ) ≤ (d.Gtt d.yw d.w).re ∧ (d.Gtt d.yw d.w).re ≤ (314/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 7 5
  rw [node_complex_tt_re_column] at hh
  change (nodeIntegerCertificate.jacobian 7 5).Contains
    ((nodeListDenominators[7]! : ℝ)*(d.Gtt d.yw d.w).re) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem family_complex_tt_im_bounds (t : NodeParameter) :
    let d := familyData t;
    -(424/100 : ℝ) ≤ (d.Gtt d.yw d.w).im ∧ (d.Gtt d.yw d.w).im ≤ -(422/100 : ℝ) := by
  let d := familyData t
  have hx : nodeFamily t ∈ nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodeJacobian_contains t.val (nodeFamily t) t.property hx 8 5
  rw [node_complex_tt_im_column] at hh
  change (nodeIntegerCertificate.jacobian 8 5).Contains
    ((nodeListDenominators[8]! : ℝ)*(d.Gtt d.yw d.w).im) at hh
  norm_num [nodeIntegerCertificate,IntegerSystem.liftBounds,RatInterval.Contains,
    nodeListJacobianColumns,IntegerSystem.boundsLiteral,nodeListScale,nodeListDenominators] at hh
  constructor <;> linarith [hh.1,hh.2]

#print axioms family_real_yy_bounds
#print axioms family_complex_tt_im_bounds

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
