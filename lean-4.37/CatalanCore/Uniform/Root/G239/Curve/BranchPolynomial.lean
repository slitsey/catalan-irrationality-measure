module

public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantDegree
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantNodes
public import CatalanCore.Uniform.Root.G239.Curve.GeometryValues

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

noncomputable def branchPoleFactor : ℂ[X] := X^2*(X-1)
noncomputable def branchPolynomial {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  d.deltaPolynomial /ₘ branchPoleFactor

theorem branchPoleFactor_monic : branchPoleFactor.Monic := by
  exact (monic_X.pow 2).mul (by simpa using (monic_X_sub_C (1 : ℂ)))

theorem branchPoleFactor_degree : branchPoleFactor.natDegree=3 := by
  unfold branchPoleFactor
  compute_degree!

theorem branchPoleFactor_dvd {P : Parameters} (d : AlgebraicData P) :
    branchPoleFactor ∣ d.deltaPolynomial := by
  have hx : (X : ℂ[X])^2 ∣ d.deltaPolynomial := by
    simpa using square_dvd_of_eval_derivative_zero d.deltaPolynomial 0
      (deltaPolynomial_zero d) (deltaPolynomial_derivative_zero d)
  obtain ⟨q,hq⟩ := hx
  have hq1 : q.eval 1=0 := by simpa [hq] using deltaPolynomial_one d
  obtain ⟨r,hr⟩ := (Polynomial.dvd_iff_isRoot).mpr hq1
  refine ⟨r,?_⟩
  rw [hq,hr]
  simp only [branchPoleFactor,Polynomial.C_1]
  ring

theorem branchPolynomial_factor {P : Parameters} (d : AlgebraicData P) :
    branchPoleFactor*d.branchPolynomial=d.deltaPolynomial := by
  have hm : d.deltaPolynomial %ₘ branchPoleFactor=0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd branchPoleFactor_monic).mpr (branchPoleFactor_dvd d)
  simpa only [branchPolynomial,hm,zero_add] using
    Polynomial.modByMonic_add_div d.deltaPolynomial branchPoleFactor

theorem branchPolynomial_degree {P : Parameters} (d : AlgebraicData P) (hn : 0<P.n0) :
    d.branchPolynomial.natDegree≤12 := by
  rw [branchPolynomial,Polynomial.natDegree_divByMonic _ branchPoleFactor_monic,branchPoleFactor_degree]
  have h := deltaPolynomial_degree d hn
  omega

theorem branchPolynomial_double_of_node {P : Parameters} (d : AlgebraicData P) (y t : ℂ)
    (ht0 : t≠0) (ht1 : t≠1) (htm : t≠-1)
    (h : d.G y t=0) (hy : d.Gy y t=0) (ht : d.Gt y t=0) :
    (X-C t)^2 ∣ d.branchPolynomial := by
  obtain ⟨q,hq⟩ := deltaPolynomial_double_of_node d y t ht0 ht1 htm h hy ht
  have he : d.deltaPolynomial.eval t=0 ∧ d.deltaPolynomial.derivative.eval t=0 := by
    constructor <;> simp [hq,Polynomial.derivative_mul,Polynomial.derivative_pow]
  rw [← branchPolynomial_factor d] at he
  have hf : branchPoleFactor.eval t≠0 := by
    simpa only [branchPoleFactor,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X] using
      mul_ne_zero (pow_ne_zero 2 ht0) (sub_ne_zero.mpr ht1)
  have hg := eval_derivative_zero_of_product branchPoleFactor d.branchPolynomial t hf he.1 he.2
  exact square_dvd_of_eval_derivative_zero _ t hg.1 hg.2

#print axioms branchPolynomial_degree
#print axioms branchPolynomial_double_of_node

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
