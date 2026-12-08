module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointSyntax
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.GapCompiler
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open EndpointCode.FiniteGaps

structure GapCode (n m : ℕ) where
  lo : Scalar n
  hi : Scalar n
  weight : Expr n m

def GapCode.check {n m : ℕ} (a b : GapCode n m) : Bool :=
  Signs.expressionEq a.lo b.lo && Signs.expressionEq a.hi b.hi && Signs.expressionEq a.weight b.weight

theorem GapCode.check_eq {n m : ℕ} (a b : GapCode n m) (h : a.check b=true) : a=b := by
  have hs : (Signs.expressionEq a.lo b.lo=true ∧ Signs.expressionEq a.hi b.hi=true) ∧
      Signs.expressionEq a.weight b.weight=true := by simpa only [check,Bool.and_eq_true] using h
  cases a
  cases b
  cases Signs.expressionEq_sound hs.1.1
  cases Signs.expressionEq_sound hs.1.2
  cases Signs.expressionEq_sound hs.2
  rfl

def listCheck {α : Type} (check : α → α → Bool) : List α → List α → Bool
  | [],[] => true
  | a::as,b::bs => check a b && listCheck check as bs
  | _,_ => false

theorem listCheck_eq {α : Type} (check : α → α → Bool)
    (sound : ∀ a b,check a b=true → a=b) (as bs : List α) (h : listCheck check as bs=true) : as=bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [listCheck]
  | cons a as ih =>
    cases bs with
    | nil => simp [listCheck] at h
    | cons b bs =>
      have hs : check a b=true ∧ listCheck check as bs=true := by
        simpa only [listCheck,Bool.and_eq_true] using h
      exact congrArg₂ List.cons (sound a b hs.1) (ih bs hs.2)

noncomputable def GapCode.value {n m : ℕ} (a : GapCode n m) (x : Fin n → ℝ) (v : Fin m → ℝ) : Piece :=
  ⟨a.weight.value x v,a.lo.eval x,a.hi.eval x⟩

def gapCodes {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (c : EndpointCode D leaves J) : List (GapCode n (leaves.length+1)) :=
  List.ofFn (fun i : Fin c.gapCount => ⟨(c.points (c.gapLo i)).q,(c.points (c.gapHi i)).q,c.gapWeight i⟩)

def phaseGapCode {n m : ℕ} (T : Phase.Table n) (f : AlgebraicFamily n)
    (i : Fin (T.blocks.length-1)) : GapCode n m :=
  let j : Fin (T.blocks.length+1) := ⟨i.val+1,by omega⟩
  ⟨((T.ranges f).get ⟨i.val,by simp only [Phase.Table.ranges,List.length_map]; omega⟩).2,
    ((T.ranges f).get ⟨i.val+1,by simp only [Phase.Table.ranges,List.length_map]; omega⟩).1,
    .const (2*(T.samples j).region.baseline-1+(if (T.samples j).left then 1 else -1)*(T.labels j : ℚ)/2)⟩

def phaseGapCodes {n m : ℕ} (T : Phase.Table n) (f : AlgebraicFamily n) : List (GapCode n m) :=
  List.ofFn (phaseGapCode T f)

def gapsCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (T : Phase.Table n) (f : AlgebraicFamily n) (c : EndpointCode D leaves J) : Bool :=
  listCheck GapCode.check (gapCodes c) (phaseGapCodes T f)

theorem gapsCheck_eq {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (T : Phase.Table n) (f : AlgebraicFamily n) (c : EndpointCode D leaves J) (hc : gapsCheck T f c=true) :
    gapCodes c=phaseGapCodes T f :=
  listCheck_eq GapCode.check GapCode.check_eq _ _ hc

#print axioms gapsCheck_eq
end CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
