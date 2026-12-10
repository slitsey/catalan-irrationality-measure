module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Algebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Division

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band Polynomial Complex
open DivisionLists

def branchExpressions {n : ℕ} : List (Scalar n)→CoefficientPolynomial n
  | [] => [ComplexScalar.constant 1 0]
  | r::rs => CoefficientPolynomial.mul [ComplexScalar.neg (realScalar r),ComplexScalar.constant 1 0] (branchExpressions rs)

 theorem branchExpressions_value {n : ℕ} (rs : List (Scalar n)) (x : Fin n→ℝ) (z : ℂ) :
    (branchExpressions rs).evalComplex x z=CoverAux.eval (branches (rs.map (fun r=>r.eval x))) z := by
  induction rs with
  | nil => simp [branchExpressions,branches,CoverAux.eval,CoefficientPolynomial.evalComplex]
  | cons r rs ih =>
    have hl : CoefficientPolynomial.evalComplex ([ComplexScalar.neg (realScalar r),ComplexScalar.constant 1 0] : CoefficientPolynomial n) x z=z-(r.eval x : ℂ) := by
      simp [CoefficientPolynomial.evalComplex,realScalar_value] <;> ring
    rw [branchExpressions,CoefficientPolynomial.evalComplex_mul,hl,ih]
    simp [eval_branches]
 theorem real_numerator_value {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ)
    (hp : RealAt p x) (z : ℂ) :
    CoverAux.eval (scalarPolynomial (p.map ComplexScalar.re) x) z=p.evalComplex x z := by
  induction p with
  | nil => simp [scalarPolynomial,CoverAux.eval,CoefficientPolynomial.evalComplex]
  | cons a p ih =>
    simp only [List.map_cons,scalarPolynomial,CoverAux.eval_add,CoverAux.eval_C,CoverAux.eval_mul,CoverAux.eval_X,
      CoefficientPolynomial.evalComplex,real_coefficient_eq_re (hp a (by simp)),ih (fun b hb=>hp b (by simp [hb]))]

/-- Fixed, syntactic identification of the geometric solver with the factored
family. These equalities mention coefficient expressions, not an unknown
solution, integral, root enclosure, phase, or sign hypothesis. -/
structure GeometryMatches (g : GeometryFormat) (f : AlgebraicFamily g.unknownCount) : Prop where
  xi : f.xi=Expr.param g.xiIndex
  eta : f.eta=Expr.param g.etaIndex
  leading : f.leading=g.A.re
  endpoint : f.endpoint=g.e
  heads : f.heads=g.heads
  numerator : f.numerator=g.N.map ComplexScalar.re
  hFactors : branchExpressions f.hRoots=g.H
  branchCoordinates : f.coordinates.rootExpressions=g.branchIndices.map Expr.param

namespace GeometryMatches
variable {g : GeometryFormat} {f : AlgebraicFamily g.unknownCount} (h : GeometryMatches g f)
include h

 theorem numerator_value (x : Fin g.unknownCount→ℝ) (z : ℂ) :
    CoverAux.eval (f.data x).N z=g.N.evalComplex x z := by
  change CoverAux.eval (scalarPolynomial f.numerator x) z=_
  rw [h.numerator]
  exact real_numerator_value g.N x (RealAt_add (RealAt_embed _ x) (geometry_free_real g x)) z

 theorem H_value (x : Fin g.unknownCount→ℝ) (z : ℂ) :
    CoverAux.eval (f.data x).H z=g.H.evalComplex x z := by
  change CoverAux.eval (branches (f.hRoots.map (fun r=>r.eval x))) z=_
  rw [←branchExpressions_value,h.hFactors]

 theorem roots_value (x : Fin g.unknownCount→ℝ) : (f.data x).roots=g.branchIndices.map x := by
  change f.coordinates.roots x=_
  rw [←CoordinateLayout.rootExpressions_value,h.branchCoordinates,List.map_map]
  rfl

 theorem xi_value (x : Fin g.unknownCount→ℝ) : (f.data x).ξ=x g.xiIndex := by
  change f.xi.eval x=_
  rw [h.xi]
  rfl
 theorem eta_value (x : Fin g.unknownCount→ℝ) : (f.data x).η=x g.etaIndex := by
  change f.eta.eval x=_
  rw [h.eta]
  rfl
 theorem leading_value (x : Fin g.unknownCount→ℝ) : (f.data x).A=g.A.re.eval x := by
  change f.leading.eval x=_
  rw [h.leading]
end GeometryMatches
#print axioms GeometryMatches.numerator_value
#print axioms GeometryMatches.H_value
#print axioms GeometryMatches.roots_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box


