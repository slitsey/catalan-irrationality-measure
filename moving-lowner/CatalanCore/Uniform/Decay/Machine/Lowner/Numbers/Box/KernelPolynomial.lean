module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryCharacteristic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityDegree
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelAux
open SolveAux Polynomial Complex DivisionLists
open scoped BigOperators
noncomputable def rationalPolynomial (p : List ℚ) : Polynomial ℂ := ofCoeffList (p.map (fun a : ℚ=>(a : ℂ)))
 theorem rationalPolynomial_eval (p : List ℚ) (z : ℂ) :
    (rationalPolynomial p).eval z=RationalPolynomial.evalComplex p z := by
  induction p with
  | nil => simp [rationalPolynomial,RationalPolynomial.evalComplex]
  | cons a p ih => simpa [rationalPolynomial,ofCoeffList_cons,RationalPolynomial.evalComplex] using congrArg (fun w=>(a : ℂ)+z*w) ih
 theorem interpret_embed {n : ℕ} (p : List ℚ) (x : Fin n→ℝ) :
    interpret (RationalPolynomial.embed p) x=rationalPolynomial p := by
  apply Polynomial.funext
  intro z
  rw [interpret_eval,RationalPolynomial.evalComplex_embed,rationalPolynomial_eval]
 theorem rationalPolynomial_add (p q : List ℚ) :
    rationalPolynomial (RationalPolynomial.add p q)=rationalPolynomial p+rationalPolynomial q := by
  apply Polynomial.funext
  intro z
  simp only [rationalPolynomial_eval,RationalPolynomial.evalComplex_add,Polynomial.eval_add]
 theorem rationalPolynomial_scale (a : ℚ) (p : List ℚ) :
    rationalPolynomial (RationalPolynomial.scale a p)=C (a : ℂ)*rationalPolynomial p := by
  apply Polynomial.funext
  intro z
  simp only [rationalPolynomial_eval,RationalPolynomial.evalComplex_scale,Polynomial.eval_mul,Polynomial.eval_C]
 theorem rationalPolynomial_mul (p q : List ℚ) :
    rationalPolynomial (RationalPolynomial.mul p q)=rationalPolynomial p*rationalPolynomial q := by
  apply Polynomial.funext
  intro z
  simp only [rationalPolynomial_eval,RationalPolynomial.evalComplex_mul,Polynomial.eval_mul]
 theorem rationalPolynomial_linear (b : ℚ) : rationalPolynomial [-b,1]=X-C (b : ℂ) := by
  simp [rationalPolynomial,ofCoeffList_cons]
  ring
 theorem rationalPolynomial_fold (js : List ℚ) (p : List ℚ) :
    rationalPolynomial (js.foldl (fun p b=>RationalPolynomial.mul p [-b,1]) p)=
      rationalPolynomial p*(js.map (fun b : ℚ=>X-C (b : ℂ))).prod := by
  induction js generalizing p with
  | nil => simp
  | cons b js ih =>
    rw [List.foldl_cons,ih,rationalPolynomial_mul,rationalPolynomial_linear]
    simp only [List.map_cons,List.prod_cons]
    ring
 theorem weighted_derivative_interpret {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) (offset : ℕ) :
    interpret ((p.zipIdx offset).map (fun (a,j)=>ComplexScalar.mul (ComplexScalar.constant (j+1) 0) a)) x=
      C ((offset+1 : ℕ) : ℂ)*interpret p x+X*(interpret p x).derivative := by
  induction p generalizing offset with
  | nil => simp [interpret_nil]
  | cons a p ih =>
    simp only [List.zipIdx_cons,List.map_cons,interpret_cons,ComplexScalar.eval_mul,ComplexScalar.eval_constant,ih,
      derivative_add,derivative_C,derivative_mul,derivative_X,zero_add,one_mul]
    push_cast
    simp only [map_add,map_mul,map_one,map_zero]
    ring
 theorem interpret_zDerivative {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret p.zDerivative x=(interpret p x).derivative := by
  cases p with
  | nil => simp [CoefficientPolynomial.zDerivative,interpret_nil]
  | cons a p =>
    rw [show CoefficientPolynomial.zDerivative (a::p)=(p.zipIdx 0).map (fun (a,j)=>ComplexScalar.mul (ComplexScalar.constant (j+1) 0) a) from rfl,
      weighted_derivative_interpret,interpret_cons]
    simp
#print axioms interpret_zDerivative
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelAux
