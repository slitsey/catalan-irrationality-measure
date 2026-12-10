module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ResidueValues
public import CatalanCore.Uniform.Root.G239.Curve.RealRootRank
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LimitFactorization
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

theorem upper_branch_residue_limits {P : Parameters} (d : AlgebraicData P) (hn : P.n0 ≠ 0)
    (r : ℂ → ℂ) (hc : ContinuousOn r {z : ℂ | 0 < z.im})
    (hr : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ c0 c1 ci : ℂ,
      (c0=0 ∨ c0= -(AlgebraicData.a3 P : ℂ) ∨ c0= -(AlgebraicData.b1 P : ℂ)) ∧
      (c1=0 ∨ c1= (AlgebraicData.a2 P : ℂ)/2 ∨ c1= -(AlgebraicData.b2 P : ℂ)) ∧
      (ci=0 ∨ ci= -(AlgebraicData.a1 P : ℂ) ∨ ci= -(AlgebraicData.beta P : ℂ)) ∧
      Tendsto (fun z : ℂ => z*r z) (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)) (𝓝 c0) ∧
      Tendsto (fun z : ℂ => (z-1)*r z) (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 c1) ∧
      Tendsto (fun z : ℂ => z*r z) (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 ci) := by
  obtain ⟨c0,hc0,ht0⟩ := finite_pole_residue_limit d false r hc hr
  obtain ⟨c1,hc1,ht1⟩ := finite_pole_residue_limit d true r hc hr
  obtain ⟨ci,hci,hti⟩ := infinity_residue_limit d r hc hr
  refine ⟨c0,c1,ci,?_,?_,infinity_residue_values d hn hci,?_,?_,hti⟩
  · simpa only [Bool.false_eq_true,ite_false] using finite_residue_values d false hc0
  · simpa only [ite_true] using finite_residue_values d true hc1
  · simpa only [finitePole,Bool.false_eq_true,ite_false,sub_zero] using ht0
  · simpa only [finitePole,ite_true] using ht1

theorem quartic_degree_near {P : Parameters} (d : AlgebraicData P) {a : ℂ}
    (hd : (d.GPolynomial a).natDegree = 4) :
    ∀ᶠ z in 𝓝 a, (d.GPolynomial z).natDegree = 4 := by
  have hp : d.GPolynomial a ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have hn : (d.GPolynomial a).coeff 4 ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
  filter_upwards [(RealRootRankCore.coefficient_continuous d 4).continuousAt.eventually (isOpen_ne.mem_nhds hn)] with z hz
  exact natDegree_eq_of_le_of_coeff_ne_zero (RealRootRankCore.quartic_degree_le d z) hz

theorem upper_branch_real_limit {P : Parameters} (d : AlgebraicData P) (a : ℝ)
    (hd : (d.GPolynomial a).natDegree = 4) (r : ℂ → ℂ)
    (hc : ContinuousOn r {z : ℂ | 0 < z.im}) (hr : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ c : ℂ, d.G c a = 0 ∧ Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c) := by
  have hp : d.GPolynomial a ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have hn : (d.GPolynomial a).coeff 4 ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
  obtain ⟨c,hc0,ht⟩ := polynomial_section_limit (convex_halfSpace_im_gt 0) (real_mem_closure_upper a) hc
    (fun i hi => (RealRootRankCore.coefficient_continuous d i).continuousAt) hn (quartic_degree_near d hd) (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [AlgebraicData.G,Polynomial.IsRoot.def] using hr z hz)
  exact ⟨c,by simpa only [AlgebraicData.G,Polynomial.IsRoot.def] using hc0,ht⟩
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
