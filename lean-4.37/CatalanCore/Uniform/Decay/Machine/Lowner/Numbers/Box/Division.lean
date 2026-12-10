module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLoop
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisorDegree
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.CoefficientLengths
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryReal
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryEquations

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux Polynomial

 theorem evalComplex_zero_of_coefficients {n : ℕ} (p : CoefficientPolynomial n)
    (x : Fin n→ℝ) (h : ∀a∈p,a.eval x=0) (z : ℂ) : p.evalComplex x z=0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [CoefficientPolynomial.evalComplex,h a (by simp),
      ih (fun b hb=>h b (by simp [hb])),mul_zero,add_zero]

 theorem geometry_division_identity (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) :
    interpret f.delta x=interpret f.quotientRemainder.1 x*interpret f.divisor x+
      interpret f.quotientRemainder.2 x := by
  have hd := geometry_divisor_coefficients f x
  exact divideMonic_identity f.divisor f.divisorDegree f.delta x hd.1 hd.2

 theorem remainder_of_rows (f : GeometryFormat) (x : Fin f.unknownCount→ℝ)
    (hrows : ∀e∈f.characteristicRows,e.eval x=0) : interpret f.quotientRemainder.2 x=0 := by
  have hr := (geometry_quotient_remainder_real f x).2
  apply Polynomial.funext
  intro z
  rw [interpret_eval,Polynomial.eval_zero]
  apply evalComplex_zero_of_coefficients
  intro a ha
  rw [real_coefficient_eq_re (hr a ha)]
  have hz := hrows a.re (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  rw [hz,Complex.ofReal_zero]

 theorem quotient_linear_of_rows (f : GeometryFormat) (x : Fin f.unknownCount→ℝ)
    (hrows : ∀e∈f.characteristicRows,e.eval x=0) :
    (f.quotientRemainder.1.getD 1 ComplexScalar.zero).re.eval x= -2*f.A.re.eval x*x f.xiIndex := by
  let e := (ComplexScalar.add (f.quotientRemainder.1.getD 1 ComplexScalar.zero)
    (ComplexScalar.mul (ComplexScalar.constant 2 0) (ComplexScalar.mul f.A (ComplexScalar.parameter f.xiIndex)))).re
  have h := hrows e (by
    unfold GeometryFormat.characteristicRows
    apply List.mem_append_right
    exact List.mem_cons_self)
  dsimp only [e,ComplexScalar.add,ComplexScalar.mul,ComplexScalar.constant,ComplexScalar.parameter,Scalar.eval,Expr.value] at h ⊢
  norm_num at h
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  linarith

 theorem quotient_constant_of_rows (f : GeometryFormat) (x : Fin f.unknownCount→ℝ)
    (hrows : ∀e∈f.characteristicRows,e.eval x=0) :
    (f.quotientRemainder.1.getD 0 ComplexScalar.zero).re.eval x=
      f.A.re.eval x*((x f.xiIndex)^2+(x f.etaIndex)^2) := by
  let xi := ComplexScalar.parameter f.xiIndex
  let eta := ComplexScalar.parameter f.etaIndex
  let e := (ComplexScalar.sub (f.quotientRemainder.1.getD 0 ComplexScalar.zero)
    (ComplexScalar.mul f.A (ComplexScalar.add (ComplexScalar.mul xi xi) (ComplexScalar.mul eta eta)))).re
  have h := hrows e (by
    unfold GeometryFormat.characteristicRows
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ List.mem_cons_self)
  dsimp only [e,xi,eta,ComplexScalar.sub,ComplexScalar.add,ComplexScalar.neg,ComplexScalar.mul,ComplexScalar.constant,ComplexScalar.parameter,Scalar.eval,Expr.value] at h ⊢
  norm_num at h
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  nlinarith only [h]

 theorem quotient_of_rows (f : GeometryFormat) (x : Fin f.unknownCount→ℝ)
    (hrows : ∀e∈f.characteristicRows,e.eval x=0) (z : ℂ) :
    f.quotientRemainder.1.evalComplex x z=
      (f.A.re.eval x : ℂ)*((z-(x f.xiIndex : ℂ))^2+(x f.etaIndex : ℂ)^2) := by
  have hreal := (geometry_quotient_remainder_real f x).1
  have hq2 : (f.quotientRemainder.1.getD 2 ComplexScalar.zero).eval x=(f.A.re.eval x : ℂ) :=
    real_coefficient_eq_re (RealAt_getD hreal 2)
  rw [evalComplex_quadratic _ (geometry_quotient_length f),
    real_coefficient_eq_re (RealAt_getD hreal 0),real_coefficient_eq_re (RealAt_getD hreal 1),hq2,
    quotient_constant_of_rows f x hrows,quotient_linear_of_rows f x hrows]
  push_cast
  ring

/-- The algebraic row equations alone imply the characteristic identity.
The actual long division is proved once at evaluated real coefficients.
There is no period equation or additional symbolic identity check. -/
theorem characteristic_of_rows (f : GeometryFormat) (x : Fin f.unknownCount→ℝ)
    (hrows : ∀e∈f.characteristicRows,e.eval x=0) (htop : f.topMatch=true) (z : ℂ) :
    (f.N.evalComplex x z)^2-(RationalPolynomial.embed f.fixedE).evalComplex x z=
      (f.A.re.eval x : ℂ)*f.divisor.evalComplex x z*((z-(x f.xiIndex : ℂ))^2+(x f.etaIndex : ℂ)^2) := by
  have hh := congrArg (fun q : Polynomial ℂ=>q.eval z) (geometry_division_identity f x)
  rw [remainder_of_rows f x hrows] at hh
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,add_zero,interpret_eval] at hh
  rw [f.delta_eval htop,quotient_of_rows f x hrows] at hh
  calc
    _ = ((f.A.re.eval x : ℂ)*((z-(x f.xiIndex : ℂ))^2+(x f.etaIndex : ℂ)^2))*f.divisor.evalComplex x z := hh
    _ = _ := by ring

 theorem characteristic_of_straight_solution (f : GeometryFormat) (p : f.IntegralSettings)
    (Y : Fin f.periodCount→(Fin f.unknownCount→ℝ)→ℝ→ℂ)
    (x : Fin f.unknownCount→ℝ) (hlen : f.equationRows.length=f.unknownCount)
    (hzero : (f.straightSystem p).value Y x=0) (htop : f.topMatch=true) (z : ℂ) :
    (f.N.evalComplex x z)^2-(RationalPolynomial.embed f.fixedE).evalComplex x z=
      (f.A.re.eval x : ℂ)*f.divisor.evalComplex x z*((z-(x f.xiIndex : ℂ))^2+(x f.etaIndex : ℂ)^2) :=
  characteristic_of_rows f x (f.straight_characteristicRows_zero p Y x hlen hzero) htop z

#print axioms geometry_division_identity
#print axioms quotient_of_rows
#print axioms characteristic_of_rows
#print axioms characteristic_of_straight_solution
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists

