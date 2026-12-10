module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ProgramRelation
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
namespace Operations.Relates
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}
variable (h : o.Relates v R)
include h

theorem map_neg {p : List A} {q : List B} (hp : List.Forall₂ R p q) :
    List.Forall₂ R (p.map o.neg) (q.map v.neg) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hab hp ih => exact List.Forall₂.cons (h.neg hab) ih

theorem map_normalize {p : List A} {q : List B} (hp : List.Forall₂ R p q) :
    List.Forall₂ R (p.map o.normalize) (q.map v.normalize) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hab hp ih => exact List.Forall₂.cons (h.normalize hab) ih

theorem normalizeRows {p : List (List A)} {q : List (List B)}
    (hp : List.Forall₂ (List.Forall₂ R) p q) :
    List.Forall₂ (List.Forall₂ R) (p.map (fun row => row.map o.normalize))
      (q.map (fun row => row.map v.normalize)) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hab hp ih => exact List.Forall₂.cons (h.map_normalize hab) ih

theorem integers (p : List ℤ) : List.Forall₂ R (p.map o.integer) (p.map v.integer) := by
  induction p with
  | nil => exact List.Forall₂.nil
  | cons a p ih => exact List.Forall₂.cons (h.integer a) ih

theorem sourceCoefficients {d : NormalizedData A} {e : NormalizedData B}
    {a0 a1 a2 a3 : A} {b0 b1 b2 b3 : B}
    (hd1 : R d.a1 e.a1) (hd2 : R d.a2 e.a2) (hd3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2)
    (h0 : R a0 b0) (h1 : R a1 b1) (h2 : R a2 b2) (h3 : R a3 b3) :
    List.Forall₂ (List.Forall₂ R) (Program.sourceCoefficients o d a0 a1 a2 a3)
      (Program.sourceCoefficients v e b0 b1 b2 b3) := by
  unfold Program.sourceCoefficients
  apply h.normalizeRows
  repeat' first
    | assumption
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | apply h.integers
    | apply h.map_neg
    | apply h.multiplyLists
    | apply h.addLists
    | apply h.scaleList
    | apply h.pow
    | apply h.add
    | apply h.neg
    | apply h.mul
    | apply h.constant
    | apply h.integer


end Operations.Relates
#print axioms Operations.Relates.sourceCoefficients
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
