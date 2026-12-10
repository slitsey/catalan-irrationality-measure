module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCore
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDerivatives

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open CatalanMeasure.Parametric Polynomial

noncomputable def realQuarticA (t : ℝ) : ℝ := t^3*(t-1)^3*(t+1)
noncomputable def realQuarticB (P : Parameters) (t : ℝ) : ℝ :=
  -t^2*(t-1)^2*(t+1)*((a2 P-b2 P)*t-(2*a3 P+b1 P)*(t-1))
noncomputable def realQuarticC {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ := t*(t-1)*d.N2Real t

theorem G_real_coefficients {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    ((realQuarticA t*r^4+realQuarticB P t*r^3+d.realQuarticC t*r^2-
      d.N3Real t*r+d.N4Real t : ℝ) : ℂ)=d.G r t := by
  simp [realQuarticA,realQuarticB,realQuarticC,G,GPolynomial,
    N2Real,N3Real,N4Real,N2,N3,N4]
  <;> ring

theorem Gy_real_coefficients {P : Parameters} (d : AlgebraicData P) (r t : ℝ) :
    ((4*realQuarticA t*r^3+3*realQuarticB P t*r^2+2*d.realQuarticC t*r-d.N3Real t : ℝ) : ℂ)=
      d.Gy r t := by
  rw [Gy_formula]
  simp [realQuarticA,realQuarticB,realQuarticC,N2Real,N3Real,N2,N3]
  <;> ring

theorem real_node_discriminant_factor {P : Parameters} (d : AlgebraicData P) :
    (realQuarticB P d.ca+2*realQuarticA d.ca*d.ya)^2-
      4*realQuarticA d.ca*(d.realQuarticC d.ca+2*realQuarticB P d.ca*d.ya+
        3*realQuarticA d.ca*d.ya^2)=d.ca^4*(d.ca-1)^4*(d.ca+1)*d.realNodeCore := by
  unfold realQuarticA realQuarticB realQuarticC realNodeCore
  ring

theorem unique_real_node_of_core {P : Parameters} (d : AlgebraicData P)
    (hc : 0<d.ca ∧ d.ca<1) (hn : d.Nodes) (hcore : d.realNodeCore<0)
    (r : ℝ) (hr : d.G r d.ca=0) : r=d.ya := by
  have hyG : realQuarticA d.ca*d.ya^4+realQuarticB P d.ca*d.ya^3+
      d.realQuarticC d.ca*d.ya^2-d.N3Real d.ca*d.ya+d.N4Real d.ca=0 := by
    have hh := congrArg Complex.re hn.1
    rw [← G_real_coefficients] at hh
    simpa only [Complex.ofReal_re,Complex.zero_re] using hh
  have hyGy : 4*realQuarticA d.ca*d.ya^3+3*realQuarticB P d.ca*d.ya^2+
      2*d.realQuarticC d.ca*d.ya-d.N3Real d.ca=0 := by
    have hh := congrArg Complex.re hn.2.1
    rw [← Gy_real_coefficients] at hh
    simpa only [Complex.ofReal_re,Complex.zero_re] using hh
  have hrG : realQuarticA d.ca*r^4+realQuarticB P d.ca*r^3+
      d.realQuarticC d.ca*r^2-d.N3Real d.ca*r+d.N4Real d.ca=0 := by
    have hh := congrArg Complex.re hr
    rw [← G_real_coefficients] at hh
    simpa only [Complex.ofReal_re,Complex.zero_re] using hh
  have hp : 0<d.ca^4*(d.ca-1)^4*(d.ca+1) := by
    have hu : d.ca-1≠0 := sub_ne_zero.mpr hc.2.ne
    have hu4 : 0<(d.ca-1)^4 := by
      simpa only [← pow_mul] using sq_pos_of_pos (sq_pos_of_ne_zero hu)
    exact mul_pos (mul_pos (pow_pos hc.1 4) hu4) (by linarith)
  have hd : (realQuarticB P d.ca+2*realQuarticA d.ca*d.ya)^2-
      4*realQuarticA d.ca*(d.realQuarticC d.ca+2*realQuarticB P d.ca*d.ya+
        3*realQuarticA d.ca*d.ya^2)<0 := by
    rw [real_node_discriminant_factor]
    exact mul_neg_of_pos_of_neg hp hcore
  apply unique_real_root_of_double_discriminant_neg (realQuarticA d.ca) (realQuarticB P d.ca)
    (d.realQuarticC d.ca) (-d.N3Real d.ca) (d.N4Real d.ca) d.ya
  · simpa only [neg_mul,sub_eq_add_neg] using hyG
  · simpa only [sub_eq_add_neg] using hyGy
  · exact hd
  · simpa only [neg_mul,sub_eq_add_neg] using hrG

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

namespace CatalanCore.Uniform.Root.G239.Curve

theorem familyData_unique_real_node (t : NodeParameter) (r : ℝ)
    (hr : (familyData t).G r (familyData t).ca=0) : r=(familyData t).ya := by
  obtain ⟨hl,hh⟩ := familyData_ca_bounds t
  apply AlgebraicData.unique_real_node_of_core (familyData t)
    ⟨by linarith,by linarith⟩ (familyData_nodes t) (familyData_realNodeCore_negative t) r hr

#print axioms familyData_unique_real_node

end CatalanCore.Uniform.Root.G239.Curve
