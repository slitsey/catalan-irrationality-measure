module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band Polynomial Complex DivisionLists

 theorem rational_pow_value (p : List ℚ) (k : ℕ) (z : ℂ) :
    RationalPolynomial.evalComplex (RationalPolynomial.pow p k) z=(RationalPolynomial.evalComplex p z)^k := by
  induction k with
  | zero => simp [RationalPolynomial.pow,RationalPolynomial.evalComplex]
  | succ k ih => rw [RationalPolynomial.pow,RationalPolynomial.evalComplex_mul,ih,pow_succ]; ring

 theorem rational_pole_fold_value (hs : List (ℚ×ℕ)) (p : List ℚ) (z : ℂ) :
    RationalPolynomial.evalComplex (hs.foldl (fun a h=>RationalPolynomial.mul a (RationalPolynomial.pow [-h.1,1] h.2)) p) z=
      RationalPolynomial.evalComplex p z*(hs.map (fun h=>(z-(h.1 : ℂ))^h.2)).prod := by
  induction hs generalizing p with
  | nil => simp
  | cons h hs ih =>
    have he : RationalPolynomial.evalComplex [-h.1,1] z=z-(h.1 : ℂ) := by
      simp [RationalPolynomial.evalComplex] <;> ring
    rw [List.foldl_cons,ih,RationalPolynomial.evalComplex_mul,rational_pow_value,he]
    simp only [List.map_cons,List.prod_cons]
    ring

 theorem real_factor_fold_value {n : ℕ} (js : List (Fin n)) (p : CoefficientPolynomial n) (x : Fin n→ℝ) (z : ℂ) :
    (js.foldl (fun a j=>CoefficientPolynomial.mul a
      [ComplexScalar.neg (ComplexScalar.parameter j),ComplexScalar.constant 1 0]) p).evalComplex x z=
      p.evalComplex x z*(js.map (fun j=>z-(x j : ℂ))).prod := by
  induction js generalizing p with
  | nil => simp
  | cons j js ih =>
    have hl : CoefficientPolynomial.evalComplex ([ComplexScalar.neg (ComplexScalar.parameter j),ComplexScalar.constant 1 0] : CoefficientPolynomial n) x z=z-(x j : ℂ) := by
      have he := congrArg (fun p : Polynomial ℂ=>p.eval z) (interpret_linear j x)
      simpa only [interpret_eval,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using he
    rw [List.foldl_cons,ih,CoefficientPolynomial.evalComplex_mul,hl]
    simp only [List.map_cons,List.prod_cons]
    ring

namespace GeometryMatches
variable {g : GeometryFormat} {f : AlgebraicFamily g.unknownCount} (h : GeometryMatches g f)
include h

 theorem pole_value (x : Fin g.unknownCount→ℝ) (z : ℂ) :
    CoverAux.eval (f.data x).P z=RationalPolynomial.evalComplex g.polePolynomial z := by
  rw [Data.P,AlgebraicFamily.data,eval_poles,h.heads,GeometryFormat.polePolynomial,rational_pole_fold_value]
  simp [List.map_map,Function.comp_def,RationalPolynomial.evalComplex]

 theorem E_value (x : Fin g.unknownCount→ℝ) (z : ℂ) :
    CoverAux.eval (f.data x).E z=(RationalPolynomial.embed g.fixedE).evalComplex x z := by
  rw [RationalPolynomial.evalComplex_embed,GeometryFormat.fixedE,
    RationalPolynomial.evalComplex_mul,RationalPolynomial.evalComplex_mul]
  simp only [Data.E,CoverAux.eval_mul,CoverAux.eval_pow,CoverAux.eval_sub,CoverAux.eval_X,CoverAux.eval_C]
  rw [h.pole_value]
  have he : RationalPolynomial.evalComplex [g.e,-(1+g.e),1] z=(z-1)*(z-(g.e : ℂ)) := by
    simp only [RationalPolynomial.evalComplex,Rat.cast_neg,Rat.cast_add,Rat.cast_one,mul_zero,add_zero]
    ring
  rw [he]
  have he' : (f.data x).e=g.e := by
    change (f.endpoint : ℝ)=(g.e : ℝ)
    exact_mod_cast h.endpoint
  rw [he']
  push_cast
  ring

 theorem realFactor_value (x : Fin g.unknownCount→ℝ) (z : ℂ) :
    g.realFactor.evalComplex x z=CoverAux.eval (branches (f.data x).roots) z := by
  rw [GeometryFormat.realFactor,real_factor_fold_value,eval_branches,h.roots_value,List.map_map]
  simp [CoefficientPolynomial.evalComplex,Function.comp_def]

 theorem divisor_value (x : Fin g.unknownCount→ℝ) (z : ℂ) :
    g.divisor.evalComplex x z=CoverAux.eval (f.data x).H z^2*CoverAux.eval (branches (f.data x).roots) z := by
  rw [GeometryFormat.divisor,CoefficientPolynomial.evalComplex_mul,CoefficientPolynomial.evalComplex_pow,
    ←h.H_value,h.realFactor_value]

 theorem characteristic (x : Fin g.unknownCount→ℝ)
    (hrows : ∀e∈g.characteristicRows,e.eval x=0) (htop : g.topMatch=true) :
    (f.data x).N^2-(f.data x).E=C (f.data x).A*(f.data x).H^2*(f.data x).Q*branches (f.data x).roots := by
  apply Polynomial.funext
  intro r
  have hc := characteristic_of_rows g x hrows htop (r : ℂ)
  rw [←h.numerator_value x (r : ℂ),←h.E_value x (r : ℂ),h.divisor_value x (r : ℂ),←h.leading_value x,←h.xi_value x,←h.eta_value x] at hc
  have he : CoverAux.eval ((f.data x).N^2-(f.data x).E) (r : ℂ)=
      CoverAux.eval (C (f.data x).A*(f.data x).H^2*(f.data x).Q*branches (f.data x).roots) (r : ℂ) := by
    simp only [CoverAux.eval_sub,CoverAux.eval_pow,CoverAux.eval_mul,CoverAux.eval_C,Data.Q,
      CoverAux.eval_add,CoverAux.eval_X,Complex.ofReal_pow]
    linear_combination hc
  rw [Band.eval_real,Band.eval_real] at he
  exact_mod_cast he
end GeometryMatches
#print axioms GeometryMatches.pole_value
#print axioms GeometryMatches.characteristic
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box



