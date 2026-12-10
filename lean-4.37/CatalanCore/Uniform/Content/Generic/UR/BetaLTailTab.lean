module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailSel

/-! # Beta lookup tail, tables

The true guard, comparison tables restricted to sub-windows (`table_restrict`), and the chain guard
of an order over a window (`chain_series`): a tiling whose point value is the conjunction of the
table values.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL TailCompiler

theorem trueGuard_series (P : ℚ) (env : List Poly) (w : Span) (hw : w.lower < w.upper) :
    guardSeries P env w betaTrueGuard = some [⟨w, true⟩] := by
  have hz : guardScore env (⟨.physical, ⟨0, .constant 1⟩, ⟨0, .constant 1⟩, ⟨0, .constant 1⟩⟩ : Affine) =
      some ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ := by
    simp [guardScore, coeffPoly, indexPoly, Poly.scale]
  unfold betaTrueGuard guardSeries
  rw [hz]
  simp only [bind, Option.bind]
  have hrows : ∀ (x : ℚ), ((⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : Score).signs P).ddAt false x = some true := by
    intro x
    simp [PhaseSigns.ddAt, PhaseSigns.rows, Score.signs, PhaseAffine.atQ]
  have hroots : ((⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : Score).signs P).roots w = [] := by
    simp [PhaseSigns.roots, PhaseSigns.rows, Score.signs, PhaseAffine.seam]
  obtain ⟨ys, hys⟩ := decisions_exists ((⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : Score).signs P) w false hw
    (fun t _ _ _ => by rw [hrows t]; simp)
  rw [hys]
  obtain ⟨c, d⟩ := decisions_spec _ w false hw ys hys
  have : ys = [⟨w, true⟩] := by
    apply Cov.ext c (cov_one hw true)
    intro t t1 t2
    obtain ⟨b, hb, hb2⟩ := (d t t1 t2).2 (by rw [hroots]; simp)
    rw [hb2, sat_one, if_pos ⟨t1, t2⟩]
    rw [hrows t] at hb
    exact hb.symm
  rw [this]

/-- The value of a chain of comparisons at a point, from the table values. -/
def chainVal {α : Type} (pv : α → α → ℚ → Option Bool) : List α → ℚ → Option Bool
  | a :: b :: rest, t =>
    match pv a b t, chainVal pv (b :: rest) t with
    | some x, some y => some (x && y)
    | _, _ => none
  | _, _ => some true

theorem chain_series {α : Type} (P : ℚ) (env : List Poly) (gp : α → α → Guard)
    (pv : α → α → ℚ → Option Bool) (w : Span) (hw : w.lower < w.upper) :
    ∀ (π : List α),
      (∀ a b pre post, π = pre ++ a :: b :: post → ∃ G, guardSeries P env w (gp a b) = some G ∧
        Cov w.lower w.upper G ∧ ∀ t, w.lower < t → t < w.upper → sat G t = pv a b t) →
      ∃ CH, guardSeries P env w (betaChainGuard gp π) = some CH ∧ Cov w.lower w.upper CH ∧
        ∀ t, w.lower < t → t < w.upper → sat CH t = chainVal pv π t
  | [], _ => by
    refine ⟨[⟨w, true⟩], ?_, cov_one hw true, fun t t1 t2 => ?_⟩
    · simpa [betaChainGuard] using trueGuard_series P env w hw
    · rw [sat_cons, if_pos ⟨t1, t2⟩]; simp [chainVal]
  | [a], _ => by
    refine ⟨[⟨w, true⟩], ?_, cov_one hw true, fun t t1 t2 => ?_⟩
    · simpa [betaChainGuard] using trueGuard_series P env w hw
    · rw [sat_cons, if_pos ⟨t1, t2⟩]; simp [chainVal]
  | a :: b :: rest, h => by
    obtain ⟨G, hG, hGc, hGs⟩ := h a b [] rest rfl
    obtain ⟨CH, hCH, hCc, hCs⟩ := chain_series P env gp pv w hw (b :: rest)
      (fun a' b' pre post hp => h a' b' (a :: pre) post (by simp [hp]))
    obtain ⟨o1, o2⟩ := overlay_spec G CH w.lower w.upper w.lower hGc hCc le_rfl
    refine ⟨mapPieces (fun p => p.1 && p.2) (overlay G CH), ?_, cov_map _ o1, fun t t1 t2 => ?_⟩
    · simp only [betaChainGuard, guardSeries, hG, hCH, bind, Option.bind, pure]
    · rw [sat_map, o2 t t1 t2, hGs t t1 t2, hCs t t1 t2]
      simp only [chainVal]
      cases pv a b t <;> cases chainVal pv (b :: rest) t <;> simp

/-- A comparison table restricted to a sub-window. -/
theorem table_restrict (P : ℚ) (env : List Poly) (a : Affine) (strict : Bool) (u w : Span)
    (hw : w.lower < w.upper) (h1 : u.lower ≤ w.lower) (h2 : w.upper ≤ u.upper) (Tab : Series Bool)
    (h : guardSeries P env u (.affine a strict) = some Tab) :
    ∃ G, guardSeries P env w (.affine a strict) = some G ∧ Cov w.lower w.upper G ∧
      ∀ t, w.lower < t → t < w.upper → sat G t = sat Tab t := by
  simp only [guardSeries] at h ⊢
  cases hz : guardScore env a with
  | none => simp [hz, bind, Option.bind] at h
  | some z =>
    simp only [hz, bind, Option.bind] at h ⊢
    obtain ⟨ys', hys', hs'⟩ := decisions_restrict (z.signs P) u w strict hw h1 h2 Tab h
    refine ⟨ys', hys', (decisions_spec _ w strict hw ys' hys').1, hs'⟩

end CatalanCore.Uniform.Content.Generic.UR
