module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Program
public import Mathlib.Data.List.Forall2

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

structure Operations.Relates {A B : Type*} (o : Operations A) (v : Operations B)
    (R : A → B → Prop) : Prop where
  constant : ∀ z den, R (o.constant z den) (v.constant z den)
  add : ∀ {a b c d}, R a c → R b d → R (o.add a b) (v.add c d)
  neg : ∀ {a b}, R a b → R (o.neg a) (v.neg b)
  mul : ∀ {a b c d}, R a c → R b d → R (o.mul a b) (v.mul c d)
  coordinate : R o.coordinate v.coordinate
  normalize : ∀ {a b}, R a b → R (o.normalize a) (v.normalize b)

namespace Operations.Relates
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}
variable (h : o.Relates v R)
include h

theorem integer (z : ℤ) : R (o.integer z) (v.integer z) := h.constant _ _

theorem pow {a : A} {b : B} (hab : R a b) (k : ℕ) : R (o.pow a k) (v.pow b k) := by
  induction k with
  | zero => exact h.integer 1
  | succ k ih => exact h.mul ih hab

theorem addLists {p q : List A} {r s : List B}
    (hp : List.Forall₂ R p r) (hq : List.Forall₂ R q s) :
    List.Forall₂ R (Program.addLists o p q) (Program.addLists v r s) := by
  induction hp generalizing q s with
  | nil => exact hq
  | @cons a b p r hab hpr ih =>
    cases hq with
    | nil => exact List.Forall₂.cons hab hpr
    | cons hcd hqs => exact List.Forall₂.cons (h.add hab hcd) (ih hqs)

theorem scaleList {a : A} {b : B} {p : List A} {q : List B}
    (hab : R a b) (hp : List.Forall₂ R p q) :
    List.Forall₂ R (Program.scaleList o a p) (Program.scaleList v b q) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hcd hp ih => exact List.Forall₂.cons (h.mul hab hcd) ih

theorem multiplyLists {p q : List A} {r s : List B}
    (hp : List.Forall₂ R p r) (hq : List.Forall₂ R q s) :
    List.Forall₂ R (Program.multiplyLists o p q) (Program.multiplyLists v r s) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hab hpr ih => exact h.addLists (h.scaleList hab hq) (List.Forall₂.cons (h.integer 0) ih)

theorem horner {t : A} {u : B} {p : List A} {q : List B}
    (htu : R t u) (hp : List.Forall₂ R p q) :
    R (Program.horner o t p) (Program.horner v u q) := by
  induction hp with
  | nil => exact h.integer 0
  | cons hab hpr ih => exact h.add hab (h.mul htu ih)

theorem nodeTaylor {t n : A} {u m : B} {p : List A} {q : List B}
    (htu : R t u) (hnm : R n m) (hp : List.Forall₂ R p q) :
    R (Program.nodeTaylor o t n p).1 (Program.nodeTaylor v u m q).1 ∧
    R (Program.nodeTaylor o t n p).2.1 (Program.nodeTaylor v u m q).2.1 ∧
    R (Program.nodeTaylor o t n p).2.2 (Program.nodeTaylor v u m q).2.2 := by
  induction hp with
  | nil => exact ⟨h.integer 0,h.integer 0,h.integer 0⟩
  | cons hab hpr ih =>
    exact ⟨h.add hab (h.mul hnm ih.1),h.add ih.1 (h.mul hnm ih.2.1),
      h.add ih.2.1 (h.mul htu ih.2.2)⟩

end Operations.Relates
#print axioms Operations.Relates.nodeTaylor
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
