module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartSource
public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}
variable (h : o.Relates v R)
include h

 theorem powersFrom_rel {p a : List A} {q b : List B}
    (hp : List.Forall₂ R p q) (ha : List.Forall₂ R a b) (n : ℕ) :
    List.Forall₂ (List.Forall₂ R) (powersFrom o p n a) (powersFrom v q n b) := by
  induction n generalizing a b with
  | zero => exact List.Forall₂.cons ha List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons ha (ih (h.multiplyLists ha hp))

 theorem powers_rel {p : List A} {q : List B} (hp : List.Forall₂ R p q) (n : ℕ) :
    List.Forall₂ (List.Forall₂ R) (powers o p n) (powers v q n) :=
  powersFrom_rel h hp (List.Forall₂.cons (h.integer 1) List.Forall₂.nil) n

 theorem scalarPowersFrom_rel {a c : A} {b d : B} (ha : R a b) (hc : R c d) (n : ℕ) :
    List.Forall₂ R (scalarPowersFrom o a n c) (scalarPowersFrom v b n d) := by
  induction n generalizing c d with
  | zero => exact List.Forall₂.cons hc List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons hc (ih (h.mul hc ha))

 theorem scalarPowers_rel {a : A} {b : B} (ha : R a b) (n : ℕ) :
    List.Forall₂ R (scalarPowers o a n) (scalarPowers v b n) :=
  scalarPowersFrom_rel h ha (h.integer 1) n

 theorem addMany_rel {p : List (List A)} {q : List (List B)}
    (hp : List.Forall₂ (List.Forall₂ R) p q) :
    List.Forall₂ R (addMany o p) (addMany v q) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hab hp ih => exact h.addLists hab ih

 theorem prefixSums_rel {p : List A} {q : List B} {a : A} {b : B}
    (hp : List.Forall₂ R p q) (ha : R a b) :
    List.Forall₂ R (prefixSums o p a) (prefixSums v q b) := by
  induction hp generalizing a b with
  | nil => exact List.Forall₂.nil
  | cons hab hp ih => exact List.Forall₂.cons (h.add ha hab) (ih (h.add ha hab))

 theorem divideOneMinus_rel {p : List A} {q : List B} (hp : List.Forall₂ R p q) :
    List.Forall₂ R (divideOneMinus o p) (divideOneMinus v q) := by
  unfold divideOneMinus
  rw [← hp.length_eq]
  exact List.forall₂_take _ (prefixSums_rel h hp (h.integer 0))

 theorem divideOneMinusPow_rel {p : List A} {q : List B} (hp : List.Forall₂ R p q) (n : ℕ) :
    List.Forall₂ R (divideOneMinusPow o n p) (divideOneMinusPow v n q) := by
  induction n generalizing p q with
  | zero => exact hp
  | succ n ih => exact ih (divideOneMinus_rel h hp)

omit h in
 theorem list_getD_rel {U V : Type*} {S : U → V → Prop} {p : List U} {q : List V}
    {a : U} {b : V} (hp : List.Forall₂ S p q) (ha : S a b) (i : ℕ) :
    S (p.getD i a) (q.getD i b) := by
  induction hp generalizing i with
  | nil => simpa using ha
  | cons hab hp ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

omit h in
 theorem map_same_rel {U V T : Type*} {S : U → V → Prop}
    (f : T → U) (g : T → V) (l : List T) (hf : ∀ t, S (f t) (g t)) :
    List.Forall₂ S (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons t l ih => exact List.Forall₂.cons (hf t) ih

 theorem ordinary_rel {cs : List (List A)} {ds : List (List B)} {m : A} {n : B}
    (hc : List.Forall₂ (List.Forall₂ R) cs ds) (hm : R m n) (degree : ℕ) :
    List.Forall₂ (List.Forall₂ R) (ordinary o cs m degree) (ordinary v ds n degree) := by
  have hzi : List.Forall₂ R [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
      [v.constant (0,1) ⟨0,0,0,0⟩,v.integer 1] :=
    .cons (h.constant _ _) (.cons (h.integer 1) .nil)
  have hz := powers_rel h hzi 8
  have hmp := scalarPowers_rel h hm 4
  unfold ordinary
  apply map_same_rel
  intro j
  apply List.forall₂_take
  apply addMany_rel h
  apply map_same_rel
  intro r
  apply h.scaleList
  · exact h.mul (h.integer _) (h.getD hmp (h.integer 0) r)
  · exact h.multiplyLists (list_getD_rel hc .nil (j+r))
      (list_getD_rel hz (.cons (h.integer 0) .nil) (8-(j+r)-j))

omit h in
 theorem zipIdx_map_rel {U V T W : Type*} {S : U → V → Prop} {F : T → W → Prop}
    {p : List U} {q : List V} (hp : List.Forall₂ S p q)
    (f : U×ℕ → T) (g : V×ℕ → W) (hf : ∀ a b i, S a b → F (f (a,i)) (g (b,i)))
    (i : ℕ) : List.Forall₂ F ((p.zipIdx i).map f) ((q.zipIdx i).map g) := by
  induction hp generalizing i with
  | nil => exact List.Forall₂.nil
  | cons hab hp ih =>
    simp only [List.zipIdx_cons,List.map_cons]
    exact List.Forall₂.cons (hf _ _ i hab) (ih (i+1))

 theorem foldAdd_rel {p : List A} {q : List B} (hp : List.Forall₂ R p q) :
    R (p.foldr o.add (o.integer 0)) (q.foldr v.add (v.integer 0)) := by
  induction hp with
  | nil => exact h.integer 0
  | cons hab hp ih => exact h.add hab ih

 theorem homogeneous_rel {cs : List (List A)} {ds : List (List B)}
    {Z Q : A} {W T : B} (hc : List.Forall₂ (List.Forall₂ R) cs ds)
    (hZ : R Z W) (hQ : R Q T) (degree : ℕ) :
    List.Forall₂ R (homogeneous o Z Q degree cs) (homogeneous v W T degree ds) := by
  have hz := scalarPowers_rel h hZ degree
  have hq := scalarPowers_rel h hQ degree
  unfold homogeneous
  induction hc with
  | nil => exact List.Forall₂.nil
  | @cons a b cs ds hab hc ih =>
    apply List.Forall₂.cons _ ih
    apply foldAdd_rel h
    apply zipIdx_map_rel hab
    intro c d i hcd
    exact h.mul hcd (h.mul (h.getD hz (h.integer 0) i)
      (h.getD hq (h.integer 0) (degree-i)))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
