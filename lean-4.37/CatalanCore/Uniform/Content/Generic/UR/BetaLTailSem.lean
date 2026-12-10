module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTail
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote6

/-! # Beta lookup tail, small semantic lemmas

Single-piece checks read back as plain series, `optList` facts, and the first-index decomposition.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

theorem optL_eq_optList {α : Type} : ∀ l : List (Option α), optL l = optList l
  | [] => rfl
  | none :: l => rfl
  | some a :: l => by simp [optL, optList, optL_eq_optList l]

theorem optList_length {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (ys : List β), optList (L.map f) = some ys → ys.length = L.length
  | [], ys, h => by simp [optList] at h; subst h; rfl
  | a :: as, ys, h => by
    cases hf : f a with
    | none => simp [optList, hf] at h
    | some b =>
      cases hr : optList (as.map f) with
      | none => simp [optList, hf, hr] at h
      | some rs =>
        simp only [List.map_cons, optList, hf, hr, Option.map_some, Option.some.injEq] at h
        subst h
        simp [optList_length f as rs hr]

theorem optList_some {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (ys : List β), optList (L.map f) = some ys → ∀ x ∈ L, ∃ b, f x = some b
  | [], ys, _, x, hx => by simp at hx
  | a :: as, ys, h, x, hx => by
    cases hf : f a with
    | none => simp [optList, hf] at h
    | some b =>
      cases hr : optList (as.map f) with
      | none => simp [optList, hf, hr] at h
      | some rs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, hf⟩
        · exact optList_some f as rs hr x hx

theorem firstIdx_decomp {α : Type} (p : α → Bool) : ∀ (pre : List α) (x : α) (post : List α),
    (∀ y ∈ pre, p y = false) → p x = true → firstIdx p (pre ++ x :: post) = some pre.length
  | [], x, post, _, hx => by simp [firstIdx, hx]
  | a :: as, x, post, hp, hx => by
    have ha := hp a List.mem_cons_self
    simp only [List.cons_append, firstIdx, ha, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [firstIdx_decomp p as x post (fun y hy => hp y (List.mem_cons_of_mem _ hy)) hx]
    simp

theorem firstIdx_spec {α : Type} (p : α → Bool) : ∀ (L : List α) (m : ℕ), firstIdx p L = some m →
    ∃ pre x post, L = pre ++ x :: post ∧ pre.length = m ∧ (∀ y ∈ pre, p y = false) ∧ p x = true
  | [], m, h => by simp [firstIdx] at h
  | a :: as, m, h => by
    simp only [firstIdx] at h
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], a, as, rfl, rfl, by simp, ha⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : firstIdx p as with
      | none => simp [hr] at h
      | some m' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨pre, x, post, e1, e2, e3, e4⟩ := firstIdx_spec p as m' hr
        refine ⟨a :: pre, x, post, by simp [e1], by simp [e2], ?_, e4⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simpa using ha
        · exact e3 y hy

theorem singleOn_guard {D : ℕ} (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok) (g : Guard)
    (b : Bool) (h : singleOn w (guardSeries D P env w g) = some b) :
    TailCompiler.guardSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan g =
      some [⟨w.toSpan, b⟩] := by
  cases hg : guardSeries D P env w g with
  | none => simp [singleOn, hg] at h
  | some xs0 =>
    obtain ⟨o, e⟩ := guardSeries_eq hD P g env w hw xs0 hg
    rw [e]
    rcases xs0 with _ | ⟨p, _ | ⟨p2, rest⟩⟩
    · simp [singleOn, hg] at h
    · simp only [singleOn, hg] at h
      by_cases hc : (p.span.lo.eq w.lo && p.span.hi.eq w.hi) = true
      · rw [if_pos hc] at h
        have hp : p.span.Ok := o p List.mem_cons_self
        simp only [Bool.and_eq_true] at hc
        have e1 := (Pt.eq_iff hp.1 hw.1).mp hc.1
        have e2 := (Pt.eq_iff hp.2 hw.2).mp hc.2
        have hb : p.val = b := Option.some.inj h
        simp only [ser, List.map_cons, List.map_nil, IPc.toPiece, ISpan.toSpan, id]
        rw [e1, e2, hb]
      · rw [if_neg hc] at h; simp at h
    · simp [singleOn, hg] at h

theorem singleOn_residue {D : ℕ} (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok)
    (a : ReciprocalAffine) (v : Sc) (h : singleOn w (residueSeries D P env w a) = some v) :
    TailCompiler.residueSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan a =
      some [⟨w.toSpan, v.toScore D⟩] := by
  cases hg : residueSeries D P env w a with
  | none => simp [singleOn, hg] at h
  | some xs0 =>
    obtain ⟨o, e⟩ := residueSeries_eq hD P env hw a hg
    rw [e]
    rcases xs0 with _ | ⟨p, _ | ⟨p2, rest⟩⟩
    · simp [singleOn, hg] at h
    · simp only [singleOn, hg] at h
      by_cases hc : (p.span.lo.eq w.lo && p.span.hi.eq w.hi) = true
      · rw [if_pos hc] at h
        have hp : p.span.Ok := o p List.mem_cons_self
        simp only [Bool.and_eq_true] at hc
        have e1 := (Pt.eq_iff hp.1 hw.1).mp hc.1
        have e2 := (Pt.eq_iff hp.2 hw.2).mp hc.2
        have hb : p.val = v := Option.some.inj h
        simp only [ser, List.map_cons, List.map_nil, IPc.toPiece, ISpan.toSpan]
        rw [e1, e2, hb]
      · rw [if_neg hc] at h; simp at h
    · simp [singleOn, hg] at h


theorem optList_mem {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (ys : List β), optList (L.map f) = some ys → ∀ y ∈ ys, ∃ x ∈ L, f x = some y
  | [], ys, h, y, hy => by simp [optList] at h; subst h; simp at hy
  | a :: as, ys, h, y, hy => by
    cases hf : f a with
    | none => simp [optList, hf] at h
    | some b =>
      cases hr : optList (as.map f) with
      | none => simp [optList, hf, hr] at h
      | some rs =>
        simp only [List.map_cons, optList, hf, hr, Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, hf⟩
        · obtain ⟨x, hx, hfx⟩ := optList_mem f as rs hr y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
