module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryPolynomial

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux
namespace RationalPolynomial

noncomputable def evalComplex : List ℚ → ℂ → ℂ
  | [],_ => 0
  | a::p,z => (a : ℂ)+z*evalComplex p z

theorem evalComplex_embed {n : ℕ} (p : List ℚ) (x : Fin n → ℝ) (z : ℂ) :
    (embed p).evalComplex x z=evalComplex p z := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (ComplexScalar.constant a 0).eval x+z*(embed p).evalComplex x z=(a : ℂ)+z*evalComplex p z
    rw [ComplexScalar.eval_constant,ih]
    simp

theorem evalComplex_add (p q : List ℚ) (z : ℂ) :
    evalComplex (add p q) z=evalComplex p z+evalComplex q z := by
  induction p generalizing q with
  | nil => simp [add,evalComplex]
  | cons a p ih => cases q with
    | nil => simp [add,evalComplex]
    | cons b q => simp only [add,evalComplex,Rat.cast_add,ih]; ring

theorem evalComplex_scale (a : ℚ) (p : List ℚ) (z : ℂ) :
    evalComplex (scale a p) z=(a : ℂ)*evalComplex p z := by
  induction p with
  | nil => simp [scale,evalComplex]
  | cons b p ih =>
    change ((a*b : ℚ) : ℂ)+z*evalComplex (scale a p) z=(a : ℂ)*((b : ℂ)+z*evalComplex p z)
    rw [Rat.cast_mul,ih]
    ring

theorem evalComplex_sub (p q : List ℚ) (z : ℂ) :
    evalComplex (sub p q) z=evalComplex p z-evalComplex q z := by
  simp [sub,evalComplex_add,evalComplex_scale,sub_eq_add_neg]

theorem evalComplex_mul (p q : List ℚ) (z : ℂ) :
    evalComplex (mul p q) z=evalComplex p z*evalComplex q z := by
  induction p with
  | nil => simp [mul,evalComplex]
  | cons a p ih =>
    simp only [mul,evalComplex_add,evalComplex_scale,evalComplex,Rat.cast_zero,ih]
    ring

theorem evalComplex_append (p q : List ℚ) (z : ℂ) :
    evalComplex (p++q) z=evalComplex p z+z^p.length*evalComplex q z := by
  induction p with
  | nil => simp [evalComplex]
  | cons a p ih => simp only [List.cons_append,evalComplex,ih,List.length_cons,pow_succ]; ring

theorem evalComplex_zero (p : List ℚ) (h : ∀ a∈p,a=0) (z : ℂ) : evalComplex p z=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := h a (by simp)
    have hp : ∀ b∈p,b=0 := fun b hb => h b (by simp [hb])
    simp only [evalComplex,ha,Rat.cast_zero,ih hp,mul_zero,add_zero]

theorem evalComplex_take (p : List ℚ) (k : ℕ)
    (h : (p.drop k).all (fun a => decide (a=0))=true) (z : ℂ) :
    evalComplex (p.take k) z=evalComplex p z := by
  have hz : evalComplex (p.drop k) z=0 := by
    apply evalComplex_zero
    simpa only [List.all_eq_true,decide_eq_true_eq] using h
  have he := evalComplex_append (p.take k) (p.drop k) z
  rw [List.take_append_drop,hz,mul_zero,add_zero] at he
  exact he.symm

end RationalPolynomial

namespace GeometryFormat

/-- The shortened discriminant used by the program is the exact N²-E;
only the fixed rational leading-coefficient check is used. -/
theorem delta_eval (f : GeometryFormat) (htop : f.topMatch=true)
    (x : Fin f.unknownCount → ℝ) (z : ℂ) :
    f.delta.evalComplex x z=(f.N.evalComplex x z)^2-
      (RationalPolynomial.embed f.fixedE).evalComplex x z := by
  have hfixed := RationalPolynomial.evalComplex_take f.fixedDelta (2*f.degreeN-3)
    (by simpa only [topMatch] using htop) z
  simp only [delta,N,CoefficientPolynomial.evalComplex_add,CoefficientPolynomial.evalComplex_scale,
    CoefficientPolynomial.evalComplex_mul,ComplexScalar.eval_constant,RationalPolynomial.evalComplex_embed]
  rw [hfixed]
  simp only [fixedDelta,RationalPolynomial.evalComplex_sub,RationalPolynomial.evalComplex_mul]
  ring

end GeometryFormat
#print axioms GeometryFormat.delta_eval
end CatalanCore.Uniform.Decay.Machine.SolveAux
