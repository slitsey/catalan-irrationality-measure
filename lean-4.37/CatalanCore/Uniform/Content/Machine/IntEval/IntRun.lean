module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntPoint
public import CatalanCore.Uniform.Content.Machine.HeadCompile

/-! # Integer evaluator, IE1: the run algebra on integer points

`R α` is the integer-point twin of `GExpr.HeadCompile.Run α`.  `single`, `overlap`, `sweepOne` and
`overlay` are the same recursions with comparisons by cross multiplication.  `overlay_toRun`:
mapping `toRun` over the integer overlay gives exactly the plain overlay of the mapped lists, for
well-formed points.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)

/-- A live range with integer-point endpoints. -/
structure R (α : Type) where
  lo : Pt
  hi : Pt
  val : α

def R.Ok {α : Type} (r : R α) : Prop := r.lo.Ok ∧ r.hi.Ok

def R.toRun {α : Type} (r : R α) : Run α := ⟨r.lo.toRat, r.hi.toRat, r.val⟩

def single {α : Type} (lo hi : Pt) (v : α) : List (R α) := if lo.lt hi then [⟨lo, hi, v⟩] else []

def overlap {α β γ : Type} (f : α → β → γ) (a : R α) (b : R β) : List (R γ) :=
  let lo := a.lo.max b.lo
  let hi := a.hi.min b.hi
  if lo.lt hi then [⟨lo, hi, f a.val b.val⟩] else []

def sweepOne {α β γ : Type} (f : α → β → γ) (a : R α) : List (R β) → List (R γ) × List (R β)
  | [] => ([], [])
  | b :: bs =>
    let here := overlap f a b
    if a.hi.lt b.hi then (here, b :: bs)
    else if a.hi.eq b.hi then (here, bs)
    else
      let rest := sweepOne f a bs
      (here ++ rest.1, rest.2)

def overlay {α β γ : Type} (f : α → β → γ) : List (R α) → List (R β) → List (R γ)
  | [], _ => []
  | a :: as, bs =>
    let step := sweepOne f a bs
    step.1 ++ overlay f as step.2

section lemmas

variable {α β γ : Type}

theorem single_ok (lo hi : Pt) (v : α) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ r ∈ single lo hi v, r.Ok := by
  intro r hr
  unfold single at hr
  split at hr
  · simp at hr; subst hr; exact ⟨hl, hh⟩
  · simp at hr

theorem single_toRun (lo hi : Pt) (v : α) (hl : lo.Ok) (hh : hi.Ok) :
    (single lo hi v).map R.toRun = GExpr.HeadCompile.single lo.toRat hi.toRat v := by
  unfold single GExpr.HeadCompile.single
  by_cases h : lo.lt hi = true
  · rw [if_pos h, if_pos ((Pt.lt_iff hl hh).mp h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h ((Pt.lt_iff hl hh).mpr h'))]; rfl

theorem overlap_ok (f : α → β → γ) (a : R α) (b : R β) (ha : a.Ok) (hb : b.Ok) :
    ∀ r ∈ overlap f a b, r.Ok := by
  intro r hr
  unfold overlap at hr
  simp only at hr
  split at hr
  · simp at hr; subst hr
    exact ⟨Pt.max_ok ha.1 hb.1, Pt.min_ok ha.2 hb.2⟩
  · simp at hr

theorem overlap_toRun (f : α → β → γ) (a : R α) (b : R β) (ha : a.Ok) (hb : b.Ok) :
    (overlap f a b).map R.toRun = Run.overlap f a.toRun b.toRun := by
  have hlo := Pt.max_ok ha.1 hb.1
  have hhi := Pt.min_ok ha.2 hb.2
  have e1 := Pt.max_toRat ha.1 hb.1
  have e2 := Pt.min_toRat ha.2 hb.2
  have hiff := Pt.lt_iff hlo hhi
  rw [e1, e2] at hiff
  unfold overlap Run.overlap
  by_cases h : (a.lo.max b.lo).lt (a.hi.min b.hi) = true
  · have h' : Max.max a.toRun.lower b.toRun.lower < Min.min a.toRun.upper b.toRun.upper := hiff.mp h
    rw [if_pos h, if_pos h']
    simp [R.toRun, e1, e2]
  · have h' : ¬ (Max.max a.toRun.lower b.toRun.lower < Min.min a.toRun.upper b.toRun.upper) :=
      fun hh => h (hiff.mpr hh)
    rw [if_neg h, if_neg h']
    rfl

theorem sweepOne_ok (f : α → β → γ) (a : R α) (ha : a.Ok) :
    ∀ (bs : List (R β)), (∀ b ∈ bs, b.Ok) →
      (∀ r ∈ (sweepOne f a bs).1, r.Ok) ∧ (∀ r ∈ (sweepOne f a bs).2, r.Ok)
  | [], _ => by simp [sweepOne]
  | b :: bs, hbs => by
    have hb : b.Ok := hbs b List.mem_cons_self
    have hrest : ∀ x ∈ bs, x.Ok := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hov := overlap_ok f a b ha hb
    unfold sweepOne
    split
    · exact ⟨hov, hbs⟩
    · split
      · exact ⟨hov, hrest⟩
      · obtain ⟨h1, h2⟩ := sweepOne_ok f a ha bs hrest
        refine ⟨?_, h2⟩
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hov r hr
        · exact h1 r hr

theorem sweepOne_toRun (f : α → β → γ) (a : R α) (ha : a.Ok) :
    ∀ (bs : List (R β)), (∀ b ∈ bs, b.Ok) →
      ((sweepOne f a bs).1.map R.toRun, (sweepOne f a bs).2.map R.toRun) =
        Run.sweepOne f a.toRun (bs.map R.toRun)
  | [], _ => by simp [sweepOne, Run.sweepOne]
  | b :: bs, hbs => by
    have hb : b.Ok := hbs b List.mem_cons_self
    have hrest : ∀ x ∈ bs, x.Ok := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hov := overlap_toRun f a b ha hb
    have ih := sweepOne_toRun f a ha bs hrest
    unfold sweepOne
    simp only [List.map_cons, Run.sweepOne]
    by_cases h1 : a.hi.lt b.hi = true
    · have h1' : a.toRun.upper < b.toRun.upper := (Pt.lt_iff ha.2 hb.2).mp h1
      rw [if_pos h1, if_pos h1']
      simp [hov]
    · have h1' : ¬ a.toRun.upper < b.toRun.upper := fun h => h1 ((Pt.lt_iff ha.2 hb.2).mpr h)
      rw [if_neg h1, if_neg h1']
      by_cases h2 : a.hi.eq b.hi = true
      · have h2' : a.toRun.upper = b.toRun.upper := (Pt.eq_iff ha.2 hb.2).mp h2
        rw [if_pos h2, if_pos h2']
        simp [hov]
      · have h2' : ¬ a.toRun.upper = b.toRun.upper := fun h => h2 ((Pt.eq_iff ha.2 hb.2).mpr h)
        rw [if_neg h2, if_neg h2']
        simp only
        rw [← ih]
        simp [hov]

theorem overlay_ok (f : α → β → γ) :
    ∀ (as : List (R α)) (bs : List (R β)), (∀ a ∈ as, a.Ok) → (∀ b ∈ bs, b.Ok) →
      ∀ r ∈ overlay f as bs, r.Ok
  | [], _, _, _ => by simp [overlay]
  | a :: as, bs, has, hbs => by
    have ha : a.Ok := has a List.mem_cons_self
    have hrest : ∀ x ∈ as, x.Ok := fun x hx => has x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := sweepOne_ok f a ha bs hbs
    intro r hr
    unfold overlay at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h1 r hr
    · exact overlay_ok f as _ hrest h2 r hr

theorem overlay_toRun (f : α → β → γ) :
    ∀ (as : List (R α)) (bs : List (R β)), (∀ a ∈ as, a.Ok) → (∀ b ∈ bs, b.Ok) →
      (overlay f as bs).map R.toRun = Run.overlay f (as.map R.toRun) (bs.map R.toRun)
  | [], _, _, _ => by simp [overlay, Run.overlay]
  | a :: as, bs, has, hbs => by
    have ha : a.Ok := has a List.mem_cons_self
    have hrest : ∀ x ∈ as, x.Ok := fun x hx => has x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := sweepOne_ok f a ha bs hbs
    have hs := sweepOne_toRun f a ha bs hbs
    have ih := overlay_toRun f as (sweepOne f a bs).2 hrest h2
    simp only [overlay, Run.overlay, List.map_cons, List.map_append]
    rw [ih, ← hs]

end lemmas

end CatalanCore.Uniform.Content.Generic.UR.IntEval
