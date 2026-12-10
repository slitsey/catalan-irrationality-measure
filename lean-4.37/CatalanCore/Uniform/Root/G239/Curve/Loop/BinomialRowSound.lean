module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightArithmetic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem binomial_next (n j : ℕ) : n.choose j*(n-j)/(j+1)=n.choose (j+1) := by
  rw [← Nat.choose_succ_right_eq]
  simp

theorem binomialRow_eq_ofFn (n count j : ℕ) :
    binomialRow n count j (n.choose j)=List.ofFn (fun k : Fin count => n.choose (j+k.val)) := by
  induction count generalizing j with
  | zero => rfl
  | succ count ih =>
    simp only [binomialRow,binomial_next,List.ofFn_succ]
    rw [ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    congr 1
    simp only [Fin.val_succ]
    omega

#print axioms binomialRow_eq_ofFn
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
