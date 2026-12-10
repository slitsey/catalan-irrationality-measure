module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Leaves
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
/-- Embed a scalar expression without adding any integral dependence. -/
def scalarExpr {n m : ℕ} : Scalar n → Expr n m
  | .const q => .const q
  | .param i => .param i
  | .integral i => Fin.elim0 i
  | .add a b => .add (scalarExpr a) (scalarExpr b)
  | .mul a b => .mul (scalarExpr a) (scalarExpr b)
  | .neg a => .neg (scalarExpr a)
 theorem scalarExpr_value {n m : ℕ} (s : Scalar n) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    (scalarExpr s).value x v=s.eval x := by
  induction s with
  | const q => rfl
  | param i => rfl
  | integral i => exact Fin.elim0 i
  | add a b ha hb => simpa only [scalarExpr,Expr.value,ha,hb,Scalar.eval]
  | mul a b ha hb => simpa only [scalarExpr,Expr.value,ha,hb,Scalar.eval]
  | neg a ha => simpa only [scalarExpr,Expr.value,ha,Scalar.eval]
/-- The finite value queries; the free reals are constructed from their values. -/
structure ValueLayout (n : ℕ) where
  leaves : List (ValueLeaf n)
  J : Scalar n
  probeLeft : Scalar n
  junctionIm : Fin leaves.length
  probeRe : Fin leaves.length
  levelLeaf : Fin leaves.length
  phaseIm : Fin leaves.length
  junctionIm_query : leaves.get junctionIm=.imW J
  probeRe_query : leaves.get probeRe=.reW probeLeft
  level_query : leaves.get levelLeaf=.L
  phaseIm_query : leaves.get phaseIm=.imPhaseInf
namespace ValueLayout
variable {n : ℕ} (v : ValueLayout n)
structure Fits {D : ClassDRationalDesign} (a : NumbersAlgebra D) (x : Fin n → ℝ) : Prop where
  junction : a.J=v.J.eval x
  probe : a.probe.1=v.probeLeft.eval x
end ValueLayout
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
