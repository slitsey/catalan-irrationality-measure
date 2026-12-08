module

public import Mathlib.Tactic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientProgram

/-- Backwards register indices with constant-time array lookup. The explicit range
test gives the same total zero/default convention as a stack's getD. -/
def readBack {α : Type} (a : Array α) (k : ℕ) (z : α) : α :=
  if k<a.size then a[a.size-1-k]?.getD z else z

@[simp] theorem readBack_empty {α : Type} (k : ℕ) (z : α) : readBack #[] k z=z := by simp [readBack]

@[simp] theorem readBack_push_zero {α : Type} (a : Array α) (v z : α) :
    readBack (a.push v) 0 z=v := by
  simp [readBack,Array.size_push,Array.getElem?_push]

@[simp] theorem readBack_push_succ {α : Type} (a : Array α) (v z : α) (k : ℕ) :
    readBack (a.push v) (k+1) z=readBack a k z := by
  by_cases hk : k<a.size
  · have hkp : k+1<(a.push v).size := by simp only [Array.size_push]; omega
    have he : (a.push v).size-1-(k+1)=a.size-1-k := by simp only [Array.size_push]; omega
    have hn : a.size-1-k≠a.size := by omega
    simp only [readBack,hkp,hk,ite_true,he,Array.getElem?_push,hn,ite_false]
  · have hkp : ¬k+1<(a.push v).size := by simp only [Array.size_push]; omega
    simp only [readBack,hkp,hk,ite_false]

#print axioms readBack_push_succ
end CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientProgram
