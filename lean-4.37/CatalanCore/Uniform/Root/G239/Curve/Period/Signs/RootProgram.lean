module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.SourceRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

structure RootQuantities (A : Type*) where
  residual : A
  inverseDefect : A
  quadratic : A
  cubic : A
  quartic : A

def programRootQuantities {A : Type*} (o : Operations A) (d : NormalizedData A)
    (coords : Fin 4 → A) (midpoint slope bulge U J : A) : RootQuantities A :=
  let X := o.mul (o.integer 2) o.coordinate
  let z := o.add midpoint (o.add (o.mul slope X)
    (o.mul bulge (o.add (o.integer 1) (o.neg (o.pow X 2)))))
  let source := Program.sourceCoefficients o d (coords 0) (coords 1) (coords 2) (coords 3)
  let cs := source.map (fun row => Program.horner o z row)
  let shifted := Program.shiftedQuartic o cs U
  let zero := o.integer 0
  ⟨o.mul J (shifted.getD 0 zero),
    o.add (o.integer 1) (o.neg (o.mul J (shifted.getD 1 zero))),
    o.mul J (shifted.getD 2 zero),o.mul J (shifted.getD 3 zero),
    o.mul J (shifted.getD 4 zero)⟩

theorem program_horner_rows_rel {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {p : List (List A)} {q : List (List B)}
    {t : A} {u : B} (hp : List.Forall₂ (List.Forall₂ R) p q) (ht : R t u) :
    List.Forall₂ R (p.map (fun row => Program.horner o t row))
      (q.map (fun row => Program.horner v u row)) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hrow htail ih => exact List.Forall₂.cons (h.horner ht hrow) ih

theorem programRootQuantities_rel {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R)
    {d : NormalizedData A} {e : NormalizedData B} {coords : Fin 4 → A} {vals : Fin 4 → B}
    {m l b U J : A} {m' l' b' U' J' : B}
    (ha1 : R d.a1 e.a1) (ha2 : R d.a2 e.a2) (ha3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2)
    (hc : ∀ i, R (coords i) (vals i))
    (hm : R m m') (hl : R l l') (hb : R b b') (hU : R U U') (hJ : R J J') :
    let p := programRootQuantities o d coords m l b U J
    let q := programRootQuantities v e vals m' l' b' U' J'
    R p.residual q.residual ∧ R p.inverseDefect q.inverseDefect ∧
      R p.quadratic q.quadratic ∧ R p.cubic q.cubic ∧ R p.quartic q.quartic := by
  have hx := h.mul (h.integer 2) h.coordinate
  have hz := h.add hm (h.add (h.mul hl hx)
    (h.mul hb (h.add (h.integer 1) (h.neg (h.pow hx 2)))))
  have hs := h.sourceCoefficients (d := d) (e := e) ha1 ha2 ha3 hb1 hb2 (hc 0) (hc 1) (hc 2) (hc 3)
  have hcs := program_horner_rows_rel h hs hz
  have hshift := h.shiftedQuartic hcs hU
  have hg (i : ℕ) := h.getD hshift (h.integer 0) i
  exact ⟨h.mul hJ (hg 0),h.add (h.integer 1) (h.neg (h.mul hJ (hg 1))),
    h.mul hJ (hg 2),h.mul hJ (hg 3),h.mul hJ (hg 4)⟩

#print axioms programRootQuantities_rel
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
