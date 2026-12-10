module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.SourceRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
namespace Operations.Relates
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}
variable (h : o.Relates v R)
include h

theorem getD {p : List A} {q : List B} {a : A} {b : B}
    (hp : List.Forall₂ R p q) (hab : R a b) (i : ℕ) : R (p.getD i a) (q.getD i b) := by
  induction hp generalizing i with
  | nil => simpa using hab
  | cons hxy hp ih =>
    cases i with
    | zero => simpa using hxy
    | succ i => simpa using ih i

theorem yTaylorCoefficients {p : List (List A)} {q : List (List B)} {yw : A} {zw : B}
    (hp : List.Forall₂ (List.Forall₂ R) p q) (hw : R yw zw) (ell j : ℕ) :
    List.Forall₂ R (Program.yTaylorCoefficients o ell yw p j)
      (Program.yTaylorCoefficients v ell zw q j) := by
  induction hp generalizing j with
  | nil => exact List.Forall₂.nil
  | cons hrow hp ih =>
    simp only [Program.yTaylorCoefficients]
    split_ifs with hj
    · exact h.map_normalize (h.addLists
        (h.scaleList (h.mul (h.integer _) (h.pow hw _)) hrow) (ih (j+1)))
    · exact ih (j+1)

theorem cubicFactor {w : A} {z : B} (hw : R w z) :
    R (Program.cubicFactor o w) (Program.cubicFactor v z) := by
  unfold Program.cubicFactor
  solve_by_elim (maxDepth := 20) only [h.normalize,h.add,h.mul,h.pow,h.constant,h.integer,h.coordinate,hw]

theorem regularCoefficients {p : List (List A)} {q : List (List B)} {w : A} {z : B}
    (hp : List.Forall₂ (List.Forall₂ R) p q) (hw : R w z) :
    List.Forall₂ R (Program.regularCoefficients o p w) (Program.regularCoefficients v q z) := by
  have ht := h.normalize (h.add hw (h.mul h.coordinate (h.cubicFactor hw)))
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hrow hp ih => exact List.Forall₂.cons (h.normalize (h.horner ht hrow)) ih

theorem transformedCoefficients {p : List (List A)} {q : List (List B)} {w yw : A} {z zw : B}
    (hp : List.Forall₂ (List.Forall₂ R) p q) (hw : R w z) (hy : R yw zw) :
    List.Forall₂ R (Program.transformedCoefficients o p w yw)
      (Program.transformedCoefficients v q z zw) := by
  have hT := h.cubicFactor hw
  have ht := h.normalize (h.add hw (h.mul h.coordinate hT))
  have h0 := h.yTaylorCoefficients hp hy 0 0
  have h1 := h.yTaylorCoefficients hp hy 1 0
  have h2 := h.yTaylorCoefficients hp hy 2 0
  have h3 := h.yTaylorCoefficients hp hy 3 0
  have h4 := h.yTaylorCoefficients hp hy 4 0
  have hj0 := h.nodeTaylor ht hw h0
  have hj1 := h.nodeTaylor ht hw h1
  unfold Program.transformedCoefficients
  apply h.map_normalize
  have hj02 := hj0.2.2
  have hj11 := hj1.2.1
  have hj12 := hj1.2.2
  repeat' first
    | assumption
    | exact h.coordinate
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | apply h.mul
    | apply h.add
    | apply h.pow
    | apply h.horner

theorem shiftedQuartic {p : List A} {q : List B} {u : A} {z : B}
    (hp : List.Forall₂ R p q) (hu : R u z) :
    List.Forall₂ R (Program.shiftedQuartic o p u) (Program.shiftedQuartic v q z) := by
  have hget (i : ℕ) := h.getD hp (h.integer 0) i
  have hhorner := h.horner hu hp
  unfold Program.shiftedQuartic
  repeat' first
    | assumption
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | apply hget
    | apply h.add
    | apply h.mul
    | apply h.integer
    | apply h.pow


end Operations.Relates
#print axioms Operations.Relates.transformedCoefficients
#print axioms Operations.Relates.shiftedQuartic
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
