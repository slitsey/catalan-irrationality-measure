module

public import CatalanCore.Uniform.Content.Generic.UR.BetaTypeGuards
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote3

/-! # Beta lookup tail, selection walk

`sel_walk`: the plain scores of a `betaSelect` (nested chooses over a list of guards), compiled on a
window `v` of a fixed window `u`, are a tiling whose point evaluation is the target `tgt`, provided
the guards' point values `val` are those of the guard series over every sub-window, the leaf of
each index has the target on the sub-windows where it is the first true guard, and `tgt` vanishes
at the seams of the guards.  Used three times (cuts, pluses); the dimension level is single-piece.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL TailCompiler

/-- Sub-windows of the walk: inside `u`, nonempty, with endpoints `u`'s or irregular. -/
structure GoodW (u : Span) (reg : ℚ → Prop) (Cx : ℚ → Prop) (w : Span) : Prop where
  lt : w.lower < w.upper
  lo : u.lower ≤ w.lower
  hi : w.upper ≤ u.upper
  endL : w.lower = u.lower ∨ ¬ reg w.lower
  endU : w.upper = u.upper ∨ ¬ reg w.upper
  ctx : ∀ t, w.lower < t → t < w.upper → reg t → Cx t

theorem sel_walk {α : Type} (P : ℚ) (env : List Poly) (u : Span) (reg : ℚ → Prop) (Cx : ℚ → Prop)
    (g : α → Guard) (f : α → GExpr) (val : α → ℚ → Option Bool) (tgt : ℚ → Option Score)
    (L0 : List α)
    (hG : ∀ x ∈ L0, ∀ w, GoodW u reg Cx w → ∃ CH, guardSeries P env w (g x) = some CH ∧
      Cov w.lower w.upper CH ∧ ∀ t, w.lower < t → t < w.upper → sat CH t = val x t)
    (hreg : ∀ t, reg t → ∀ x ∈ L0, ∃ b, val x t = some b)
    (hN : ∀ x ∈ L0, ∀ t, u.lower < t → t < u.upper → val x t = none → tgt t = none)
    (hR : ∀ w, GoodW u reg Cx w → ∃ t, w.lower < t ∧ t < w.upper ∧ reg t)
    (hK : ∀ pre x post, L0 = pre ++ x :: post → ∀ w, GoodW u reg Cx w →
      (∀ t, w.lower < t → t < w.upper → reg t →
        (∀ y ∈ pre, val y t = some false) ∧ val x t = some true) →
      ∃ ys, scoreSeries P env w (f x) = some ys ∧ Cov w.lower w.upper ys ∧
        ∀ t, w.lower < t → t < w.upper → sat ys t = tgt t) :
    ∀ (L pre : List α), L0 = pre ++ L → ∀ v, GoodW u reg Cx v →
      (∀ t, v.lower < t → t < v.upper → reg t →
        (∀ y ∈ pre, val y t = some false) ∧ ∃ x ∈ L, val x t = some true) →
      ∃ ys, scoreSeries P env v (betaSelect g f L) = some ys ∧ Cov v.lower v.upper ys ∧
        ∀ t, v.lower < t → t < v.upper → sat ys t = tgt t
  | [], pre, hL, v, hv, hT => by
    obtain ⟨t, h1, h2, h3⟩ := hR v hv
    obtain ⟨_, x, hx, _⟩ := hT t h1 h2 h3
    simp at hx
  | x :: xs, pre, hL, v, hv, hT => by
    have hx0 : x ∈ L0 := by rw [hL]; simp
    obtain ⟨CH, hCH, hcov, hsat⟩ := hG x hx0 v hv
    -- goodness and guard facts of the pieces
    have hpiece : ∀ p ∈ CH, GoodW u reg Cx p.span ∧
        (∀ t, p.span.lower < t → t < p.span.upper → sat CH t = some p.value ∧ val x t = some p.value) := by
      intro p hp
      have hmem := cov_mem hcov p hp
      have hlt := cov_lt hcov p hp
      obtain ⟨e1, e2⟩ := cov_endpoints hcov p hp
      have hval : ∀ t, p.span.lower < t → t < p.span.upper →
          sat CH t = some p.value ∧ val x t = some p.value := by
        intro t h1 h2
        have := sat_in_piece hcov p hp t h1 h2
        refine ⟨this, ?_⟩
        rw [← hsat t (by linarith [hmem.1]) (by linarith [hmem.2]), this]
      refine ⟨⟨hlt, by linarith [hv.lo, hmem.1], by linarith [hv.hi, hmem.2], ?_, ?_, ?_⟩, hval⟩
      · rcases e1 with he | ⟨a1, a2, a3⟩
        · rcases hv.endL with h | h
          · left; rw [he]; exact h
          · right; rw [he]; exact h
        · right
          intro hr
          obtain ⟨b, hb⟩ := hreg _ hr x hx0
          rw [← hsat _ a1 a2, a3] at hb
          simp at hb
      · rcases e2 with he | ⟨a1, a2, a3⟩
        · rcases hv.endU with h | h
          · left; rw [he]; exact h
          · right; rw [he]; exact h
        · right
          intro hr
          obtain ⟨b, hb⟩ := hreg _ hr x hx0
          rw [← hsat _ a1 a2, a3] at hb
          simp at hb
      · intro t t1 t2 t3
        exact hv.ctx t (by linarith [hmem.1]) (by linarith [hmem.2]) t3
    have hex : ∀ p ∈ CH, ∃ r, (fun (w : Span) (b : Bool) =>
        if b then scoreSeries P env w (f x) else scoreSeries P env w (betaSelect g f xs)) p.span p.value
          = some r ∧ Cov p.span.lower p.span.upper r ∧
          ∀ t, p.span.lower < t → t < p.span.upper → sat r t = tgt t := by
      intro p hp
      obtain ⟨hgw, hpv⟩ := hpiece p hp
      cases hb : p.value with
      | true =>
        obtain ⟨ys, h1, h2, h3⟩ := hK pre x xs hL p.span hgw (fun t t1 t2 t3 => by
          refine ⟨(hT t (by linarith [(cov_mem hcov p hp).1, hgw.lt]) (by linarith [(cov_mem hcov p hp).2]) t3).1, ?_⟩
          have := (hpv t t1 t2).2
          rw [hb] at this; exact this)
        exact ⟨ys, by simp [h1], h2, h3⟩
      | false =>
        have hmem := cov_mem hcov p hp
        obtain ⟨ys, h1, h2, h3⟩ := sel_walk P env u reg Cx g f val tgt L0 hG hreg hN hR hK xs (pre ++ [x])
          (by rw [hL]; simp) p.span hgw (fun t t1 t2 t3 => by
            have hh := hT t (by linarith [hmem.1]) (by linarith [hmem.2]) t3
            have hxf : val x t = some false := by
              have := (hpv t t1 t2).2; rw [hb] at this; exact this
            refine ⟨?_, ?_⟩
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hh.1 y hy
              · simp at hy; rw [hy]; exact hxf
            · obtain ⟨x', hx', hv'⟩ := hh.2
              rcases List.mem_cons.mp hx' with rfl | hx'
              · rw [hxf] at hv'; simp at hv'
              · exact ⟨x', hx', hv'⟩)
        exact ⟨ys, by simp [h1], h2, h3⟩
    obtain ⟨ys, hys, hc, hpc, hbd⟩ := refine_spec
      (fun (w : Span) (b : Bool) =>
        if b then scoreSeries P env w (f x) else scoreSeries P env w (betaSelect g f xs))
      CH v.lower v.upper hcov (fun p hp => by
        obtain ⟨r, h1, h2, _⟩ := hex p hp
        exact ⟨r, h1, h2⟩)
    refine ⟨ys, ?_, hc, fun t ht1 ht2 => ?_⟩
    · simp only [betaSelect, scoreSeries, hCH, bind, Option.bind]
      exact hys
    · by_cases hn : sat CH t = none
      · rw [hbd t ht1 ht2 hn]
        have hvn : val x t = none := by rw [← hsat t ht1 ht2]; exact hn
        exact (hN x hx0 t (by linarith [hv.lo]) (by linarith [hv.hi]) hvn).symm
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
        obtain ⟨p, hp, a1, a2, a3⟩ := sat_some_piece hb
        obtain ⟨r, h1, h2, h3⟩ := hex p hp
        rw [hpc p hp r h1 t a1 a2, h3 t a1 a2]
