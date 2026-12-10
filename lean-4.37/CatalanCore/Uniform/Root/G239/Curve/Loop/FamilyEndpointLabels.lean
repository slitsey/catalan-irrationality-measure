module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.BoundaryPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.Loop.OrderedLabels
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RealLabels
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEndpoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve LoopLabels
open CatalanCore.Uniform.Decay.Machine.RH
open scoped BigOperators

theorem family_negative_root_eq_sheet (t : NodeParameter) {v : ℂ}
    (hv : (familyData t).G v ((-19/20:ℝ):ℂ)=0) : ∃ k,v=(familyPrepared t).y k ((-19/20:ℝ):ℂ) := by
  have hx := family_negative_endpoint t
  rw [← familyPrepared_ends_endpoint t] at hx
  rw [← familyPrepared_data t] at hv
  exact boundary_root_eq_sheet (familyPrepared t).regular (familyPrepared t).sheets 2 hx
    (by norm_num) (by norm_num) (by norm_num) hv

theorem family_negative_sum (t : NodeParameter) :
    (∑ k,((familyPrepared t).y k ((-19/20:ℝ):ℂ)).re)<3 := by
  let S := familyPrepared t
  have hx := family_negative_endpoint t
  rw [← familyPrepared_ends_endpoint t] at hx
  have hca : 0<S.data.ca := lt_trans S.ends.order.2.2.2.1 S.regular.ca_between.1
  have hh := sum_sheets_real S.regular S.sheets 2 hx (by norm_num) (by norm_num)
    (by norm_num) (by linarith : (-19/20:ℝ)≠S.data.ca)
  have hre := congrArg Complex.re hh
  norm_num [AlgebraicData.a2,AlgebraicData.b2,AlgebraicData.a3,AlgebraicData.b1,
    CatalanCore.GNV.g239,Complex.re_sum] at hre
  change (∑ k,(S.y k ((-19/20:ℝ):ℂ)).re)<3
  have hrat : ((-19/20:ℝ):ℂ)=-(19/20:ℂ) := by push_cast; ring
  rw [hrat]
  linarith

theorem family_negative_labels (t : NodeParameter) (a b c : ℂ)
    (ha : (familyData t).G a ((-19/20:ℝ):ℂ)=0) (hb : (familyData t).G b ((-19/20:ℝ):ℂ)=0)
    (hc : (familyData t).G c ((-19/20:ℝ):ℂ)=0)
    (has : 3<a.re) (hbc : c.re<b.re) (hab : b.re<a.re) (hc0 : 0<c.re) :
    a=(familyPrepared t).y 0 ((-19/20:ℝ):ℂ) ∧ b=(familyPrepared t).y 1 ((-19/20:ℝ):ℂ) ∧
      c=(familyPrepared t).y 3 ((-19/20:ℝ):ℂ) := by
  let S := familyPrepared t
  have hx := family_negative_endpoint t
  rw [← familyPrepared_ends_endpoint t] at hx
  obtain ⟨h23,h31,h10⟩ := quartic_interval_two_order S.regular S.sheets S.localEnds hx
  obtain ⟨i,hi⟩ := family_negative_root_eq_sheet t ha
  obtain ⟨j,hj⟩ := family_negative_root_eq_sheet t hb
  obtain ⟨k,hk⟩ := family_negative_root_eq_sheet t hc
  have he := ordered_four_labels (fun q => (S.y q ((-19/20:ℝ):ℂ)).re) a.re b.re c.re h23 h31 h10
    ⟨i,congrArg Complex.re hi⟩ ⟨j,congrArg Complex.re hj⟩ ⟨k,congrArg Complex.re hk⟩
    hab hbc hc0 ((family_negative_sum t).trans has)
  have hreality (q : Fin 4) : (S.y q ((-19/20:ℝ):ℂ)).im=0 :=
    S.sheets.trace_im_eq_zero 2 hx (by norm_num) q (by simp [Ends.sheet])
  have hai : a.im=0 := by rw [hi]; exact hreality i
  have hbi : b.im=0 := by rw [hj]; exact hreality j
  have hci : c.im=0 := by rw [hk]; exact hreality k
  exact ⟨Complex.ext he.1 (hai.trans (hreality 0).symm),
    Complex.ext he.2.1 (hbi.trans (hreality 1).symm),
    Complex.ext he.2.2 (hci.trans (hreality 3).symm)⟩

#print axioms family_negative_labels
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
