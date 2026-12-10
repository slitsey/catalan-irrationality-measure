module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntDeq

/-! # Call tables (generic band layout)

A layered evaluator (`padI`, `sumLayerI`, `chooseLayerI`, ...) calls its inner evaluator on a list
of windows.  `memoCall tbl f` answers a call from a table of (key, value) pairs and falls back to
`f` on a key not listed.  `memoCall_eq`: if every listed pair agrees with `f` (`tblOk`, a Boolean
checked in groups, one declaration per group), `memoCall tbl f = f`.  So a root checks the inner
calls in bands against literal values, and evaluates the layers above the cut on the table: no
layer-specific assembly lemma.  Used by the Beta head and tail band modules.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval


/-- The call table lookup. -/
def memoCall {K V : Type} [DecidableEq K] (tbl : List (K × V)) (f : K → V) (k : K) : V :=
  match tbl.find? (fun p => decide (p.1 = k)) with
  | some p => p.2
  | none => f k

/-- The table agrees with `f` on every listed key (a Boolean, checked group by group). -/
def tblOk {K V : Type} [DecidableEq K] [DecidableEq V] (f : K → V) (tbl : List (K × V)) : Bool :=
  tbl.all fun p => decide (f p.1 = p.2)

theorem tblOk_append {K V : Type} [DecidableEq K] [DecidableEq V] (f : K → V)
    (a b : List (K × V)) : tblOk f (a ++ b) = (tblOk f a && tblOk f b) := by
  simp only [tblOk, List.all_append]

theorem memoCall_eq {K V : Type} [DecidableEq K] [DecidableEq V] (tbl : List (K × V)) (f : K → V)
    (h : tblOk f tbl = true) : memoCall tbl f = f := by
  funext k
  unfold memoCall
  cases hf : tbl.find? (fun p => decide (p.1 = k)) with
  | none => rfl
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hk0 := List.find?_some hf
    have hk : p.1 = k := of_decide_eq_true hk0
    have := (List.all_eq_true.mp h) p hp
    simp only [decide_eq_true_eq] at this
    simp only
    rw [← this, hk]

/-- Three-argument form. -/
def memo3 {A B C V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (tbl : List ((A × B × C) × V)) (f : A → B → C → V) : A → B → C → V :=
  fun a b c => memoCall tbl (fun k => f k.1 k.2.1 k.2.2) (a, b, c)

/-- The table agrees with a three-argument `f`. -/
def tbl3Ok {A B C V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq V]
    (f : A → B → C → V) (tbl : List ((A × B × C) × V)) : Bool :=
  tblOk (fun k => f k.1 k.2.1 k.2.2) tbl

theorem tbl3Ok_append {A B C V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq V]
    (f : A → B → C → V) (a b : List ((A × B × C) × V)) :
    tbl3Ok f (a ++ b) = (tbl3Ok f a && tbl3Ok f b) := tblOk_append _ _ _

theorem memo3_eq {A B C V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq V]
    (tbl : List ((A × B × C) × V)) (f : A → B → C → V) (h : tbl3Ok f tbl = true) :
    memo3 tbl f = f := by
  funext a b c
  unfold memo3
  rw [memoCall_eq tbl _ h]

/-- Two-argument form. -/
def memo2 {A B V : Type} [DecidableEq A] [DecidableEq B]
    (tbl : List ((A × B) × V)) (f : A → B → V) : A → B → V :=
  fun a b => memoCall tbl (fun k => f k.1 k.2) (a, b)

def tbl2Ok {A B V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]
    (f : A → B → V) (tbl : List ((A × B) × V)) : Bool :=
  tblOk (fun k => f k.1 k.2) tbl

theorem tbl2Ok_append {A B V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]
    (f : A → B → V) (a b : List ((A × B) × V)) :
    tbl2Ok f (a ++ b) = (tbl2Ok f a && tbl2Ok f b) := tblOk_append _ _ _

theorem memo2_eq {A B V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]
    (tbl : List ((A × B) × V)) (f : A → B → V) (h : tbl2Ok f tbl = true) :
    memo2 tbl f = f := by
  funext a b
  unfold memo2
  rw [memoCall_eq tbl _ h]

#print axioms memoCall_eq
#print axioms memo3_eq
#print axioms memo2_eq

end CatalanCore.Uniform.Content.Generic.UR.IntEval
