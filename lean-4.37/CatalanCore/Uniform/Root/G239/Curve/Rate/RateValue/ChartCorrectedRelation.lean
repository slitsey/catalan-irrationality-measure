module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
variable {A B : Type*} {o : Operations A} {v : Operations B} {R : A → B → Prop}

 theorem corrected_rel (h : o.Relates v R) {d : NormalizedData A} {e : NormalizedData B}
    {cs : List (List A)} {ds : List (List B)}
    (hc : List.Forall₂ (List.Forall₂ R) cs ds) (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2) :
    List.Forall₂ (List.Forall₂ R) (corrected o d cs) (corrected v e ds) := by
  have hz : List.Forall₂ R [o.integer 0,o.integer 1] [v.integer 0,v.integer 1] :=
    .cons (h.integer 0) (.cons (h.integer 1) .nil)
  have hzm : List.Forall₂ R [o.integer (-1),o.integer 1] [v.integer (-1),v.integer 1] :=
    .cons (h.integer (-1)) (.cons (h.integer 1) .nil)
  have hzi : List.Forall₂ R [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
      [v.constant (0,1) ⟨0,0,0,0⟩,v.integer 1] :=
    .cons (h.constant _ _) (.cons (h.integer 1) .nil)
  have hB := h.multiplyLists hz hzm
  have hD := h.multiplyLists hB (h.multiplyLists hzi hzi)
  have hR := h.multiplyLists hzi (addMany_rel h
    (.cons (h.scaleList (h.neg hb1) (h.multiplyLists hzm hzi))
      (.cons (h.scaleList (h.neg hb2) (h.multiplyLists hz hzi))
        (.cons (h.scaleList (h.integer (-1)) hB) .nil))))
  have hrp := powers_rel h hR 4
  have hdp := powers_rel h hD 4
  have hbp := powers_rel h hB 4
  unfold corrected
  apply map_same_rel
  intro j
  apply List.forall₂_take
  apply divideOneMinusPow_rel h
  apply List.forall₂_drop
  apply h.multiplyLists (list_getD_rel hbp .nil j)
  apply addMany_rel h
  apply map_same_rel
  intro r
  apply h.scaleList (h.integer _)
  apply h.multiplyLists (list_getD_rel hc .nil (j+r))
  exact h.multiplyLists (list_getD_rel hrp .nil r) (list_getD_rel hdp .nil (4-(j+r)))

#print axioms corrected_rel
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
