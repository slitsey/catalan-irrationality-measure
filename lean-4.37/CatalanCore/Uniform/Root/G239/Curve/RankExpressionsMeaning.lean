module
public import CatalanCore.Uniform.Root.G239.Curve.RankExpressionsData
public import CatalanCore.Uniform.Root.G239.Curve.RealQuartic
public import CatalanCore.Uniform.Root.G239.Curve.QuarticSturm
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open RankExpression AlgebraicData
noncomputable def physicalValues (v : Fin 4 → ℝ) (x : ℝ) : Fin 5 → ℝ :=
  ![v 0,v 1,v 2,v 3,x]
noncomputable def monicValues (v : Fin 4 → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  ![monicB CatalanCore.GNV.g239 x,(coefficientData CatalanCore.GNV.g239 v).monicC x,
    (coefficientData CatalanCore.GNV.g239 v).monicD x,
    (coefficientData CatalanCore.GNV.g239 v).monicE x]

theorem coefficientExpr_meaning (v : Fin 4 → ℝ) (x : ℝ) (i : Fin 4)
    (h0 : x ≠ 0) (h1 : x ≠ 1) (hm : x ≠ -1) :
    realEval (physicalValues v x) (coefficientExpr i) = monicValues v x i := by
  have hu : x-1 ≠ 0 := sub_ne_zero.mpr h1
  have hv : x+1 ≠ 0 := by intro hh; apply hm; linarith
  fin_cases i
  all_goals norm_num [realEval,physicalValues,monicValues,coefficientExpr,coefficientData,
    monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,A0,A1,A3,B0,B1,B4,C0,C2,
    a1,a2,a3,beta,b1,b2,CatalanCore.GNV.g239]
  all_goals field_simp [h0,hu,hv] <;> ring

theorem dExpr_meaning (x : Fin 4 → ℝ) :
    realEval x dExpr = quarticSturmD (x 0) (x 1) (x 2) (x 3) := by
  norm_num [dExpr,realEval,quarticSturmD] <;> ring

theorem eExpr_meaning (x : Fin 4 → ℝ) :
    realEval x eExpr = quarticSturmE (x 0) (x 1) (x 2) (x 3) := by
  norm_num [eExpr,realEval,quarticSturmE] <;> ring

theorem qExpr_meaning (x : Fin 4 → ℝ) :
    realEval x qExpr = 6*(x 3)^2-3*(x 0)*(x 3)*(x 2)+(x 1)*(x 2)^2 := by
  norm_num [qExpr,realEval] <;> ring

theorem sExpr_meaning (x : Fin 4 → ℝ) :
    realEval x sExpr = (x 2)*((x 0)*(x 2)-4*(x 3)) := by
  norm_num [sExpr,realEval,mul_comm]
#print axioms coefficientExpr_meaning
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
