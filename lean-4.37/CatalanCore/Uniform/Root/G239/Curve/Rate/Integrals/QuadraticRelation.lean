module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticProgram
public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem quadraticFactor_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {a b w : A} {a' b' w' : B}
    (ha : R a a') (hb : R b b') (hw : R w w') :
    R (quadraticFactor o a b w) (quadraticFactor v a' b' w') := by
  unfold quadraticFactor
  solve_by_elim (maxDepth := 20) only [h.normalize,h.add,h.mul,h.neg,h.integer,h.coordinate,ha,hb,hw]

theorem quadraticPoint_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {a b w : A} {a' b' w' : B}
    (ha : R a a') (hb : R b b') (hw : R w w') :
    R (quadraticPoint o a b w) (quadraticPoint v a' b' w') := by
  exact h.normalize (h.add hw (h.mul h.coordinate (quadraticFactor_relates h ha hb hw)))

theorem quadraticDerivative_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {a b w : A} {a' b' w' : B}
    (ha : R a a') (hb : R b b') (hw : R w w') :
    R (quadraticDerivative o a b w) (quadraticDerivative v a' b' w') := by
  unfold quadraticDerivative
  solve_by_elim (maxDepth := 20) only [h.normalize,h.add,h.mul,h.neg,h.integer,h.coordinate,ha,hb,hw]

theorem quadraticRegular_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {cs : List (List A)} {ds : List (List B)}
    {a b w : A} {a' b' w' : B} (ha : R a a') (hb : R b b') (hw : R w w')
    (hp : List.Forall₂ (List.Forall₂ R) cs ds) :
    List.Forall₂ R (quadraticRegular o cs a b w) (quadraticRegular v ds a' b' w') := by
  have ht := quadraticPoint_relates h ha hb hw
  induction hp with
  | nil => exact .nil
  | cons hrow hp ih => exact .cons (h.normalize (h.horner ht hrow)) ih

theorem quadraticTransformed_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {cs : List (List A)} {ds : List (List B)}
    {a b w yw : A} {a' b' w' yw' : B} (ha : R a a') (hb : R b b') (hw : R w w')
    (hy : R yw yw') (hp : List.Forall₂ (List.Forall₂ R) cs ds) :
    List.Forall₂ R (quadraticTransformed o cs a b w yw) (quadraticTransformed v ds a' b' w' yw') := by
  have hT := quadraticFactor_relates h ha hb hw
  have ht := quadraticPoint_relates h ha hb hw
  have h0 := h.yTaylorCoefficients hp hy 0 0
  have h1 := h.yTaylorCoefficients hp hy 1 0
  have h2 := h.yTaylorCoefficients hp hy 2 0
  have h3 := h.yTaylorCoefficients hp hy 3 0
  have h4 := h.yTaylorCoefficients hp hy 4 0
  have hj0 := h.nodeTaylor ht hw h0
  have hj1 := h.nodeTaylor ht hw h1
  have hj02 := hj0.2.2
  have hj11 := hj1.2.1
  have hj12 := hj1.2.2
  unfold quadraticTransformed
  apply h.map_normalize
  repeat' first
    | assumption
    | exact h.coordinate
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | apply h.mul
    | apply h.add
    | apply h.pow
    | apply h.horner

#print axioms quadraticTransformed_relates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
