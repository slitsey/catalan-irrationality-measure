module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientProgram
open CatalanCore.Uniform.Decay.CurveSign

/-- Actual stored derivative values. A function-valued cache may be eta-expanded
by native compilation; this Array cannot retain arithmetic thunks. -/
structure CachedJet (n : ℕ) where
  value : RatInterval
  columns : Array RatInterval

namespace CachedJet

def column {n : ℕ} (c : CachedJet n) (k : Fin n) : RatInterval := c.columns[k.val]?.getD (RatInterval.point 0)

def toJet {n : ℕ} (c : CachedJet n) : Expr.Jet n := ⟨c.value,c.column⟩

def ofJet {n : ℕ} (j : Expr.Jet n) : CachedJet n := ⟨j.value,Array.ofFn j.column⟩

@[simp] theorem ofJet_toJet {n : ℕ} (j : Expr.Jet n) : (ofJet j).toJet=j := by
  cases j with
  | mk v c =>
    change Expr.Jet.mk v (fun k => (Array.ofFn c)[k.val]?.getD (RatInterval.point 0))=Expr.Jet.mk v c
    congr 1
    ext k
    simp [Array.getElem?_ofFn,k.isLt]

end CachedJet
#print axioms CachedJet.ofJet_toJet
end CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientProgram
