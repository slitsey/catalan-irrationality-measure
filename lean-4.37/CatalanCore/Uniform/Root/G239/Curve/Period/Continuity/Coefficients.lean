module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.QuarticBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial CatalanMeasure.Parametric

/-- Only the four varying coefficients enter the quartic polynomial. -/
theorem quartic_family_coefficient_continuous {T : Type*} [TopologicalSpace T] {P : Parameters}
    (d : T → AlgebraicData P) (hv : ∀ i, Continuous (fun t => (d t).v i)) (i : ℕ) :
    Continuous (fun p : T × ℂ => ((d p.1).GPolynomial p.2).coeff i) := by
  have hv' (a : Fin 4) : Continuous (fun p : T × ℂ => (((d p.1).v a : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hv a).comp continuous_fst)
  have hv0 : Continuous (fun p : T × ℂ => (d p.1).v 0) := (hv 0).comp continuous_fst
  have hv1 : Continuous (fun p : T × ℂ => (d p.1).v 1) := (hv 1).comp continuous_fst
  have hv2 : Continuous (fun p : T × ℂ => (d p.1).v 2) := (hv 2).comp continuous_fst
  have hv3 : Continuous (fun p : T × ℂ => (d p.1).v 3) := (hv 3).comp continuous_fst
  simp only [AlgebraicData.GPolynomial, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  simp only [AlgebraicData.N2, AlgebraicData.N3, AlgebraicData.N4, AlgebraicData.A1,
    AlgebraicData.B1, AlgebraicData.C0, AlgebraicData.C2]
  split_ifs <;> fun_prop

theorem node_family_continuous : Continuous nodeFamily := (Classical.choose_spec exists_node_family).1

theorem family_v_continuous (i : Fin 4) : Continuous (fun t : NodeParameter => (familyData t).v i) := by
  have hn := node_family_continuous
  fin_cases i <;> dsimp [familyData, dataOfCoordinates] <;> fun_prop

theorem family_quartic_coefficient_continuous (i : ℕ) :
    Continuous (fun p : NodeParameter × ℂ => ((familyData p.1).GPolynomial p.2).coeff i) :=
  quartic_family_coefficient_continuous familyData family_v_continuous i

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

