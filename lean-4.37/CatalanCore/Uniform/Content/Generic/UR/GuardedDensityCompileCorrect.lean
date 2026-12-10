module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompileEval

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity

/-- Every constructor compiles to exactly one active affine germ with its continuum value.
The subsequent emission proof removes only the finitely many endpoint seams. -/
theorem GExpr.compile_active (E : GExpr) (B : ℕ) (env : List ℤ) (x : ℝ)
    (hx : 0 < x) (hB : E.FloorBound B env x) :
    ∃ f : Form, Piece.active x (E.compileAt B env) = [f] ∧ formValue f x = E.contAt env x := by
  classical
  induction E generalizing env with
  | affine a b offset =>
      refine ⟨⟨a.eval env, b.eval env⟩, ?_, rfl⟩
      simp [GExpr.compileAt, Piece.active, rootGuard]
  | integer a =>
      have ha := IExpr.compile_active a B env x hx hB
      refine ⟨⟨(a.cont env x : ℚ), 0⟩, ?_, ?_⟩
      · simp [GExpr.compileAt, Piece.active_map, ha]
      · simp [formValue, GExpr.contAt]
  | add a b iha ihb =>
      obtain ⟨ha, hb⟩ := hB
      obtain ⟨fa, hfa, hva⟩ := iha env ha
      obtain ⟨fb, hfb, hvb⟩ := ihb env hb
      refine ⟨addForms fa fb, ?_, ?_⟩
      · simp [GExpr.compileAt, Piece.active_pair, hfa, hfb]
      · rw [formValue_add, hva, hvb]
        rfl
  | scale c a ih =>
      obtain ⟨fa, hfa, hva⟩ := ih env hB
      refine ⟨scaleForm c fa, ?_, ?_⟩
      · simp [GExpr.compileAt, Piece.active_map, hfa]
      · rw [formValue_scale, hva]
        rfl
  | indexScale c a ih =>
      obtain ⟨fa, hfa, hva⟩ := ih env hB
      refine ⟨scaleForm (c.eval env) fa, ?_, ?_⟩
      · simp [GExpr.compileAt, Piece.active_map, hfa]
      · rw [formValue_scale, hva]
        simp only [GExpr.contAt, Rat.cast_intCast]
  | choose g a b iha ihb =>
      obtain ⟨hgb, hbranch⟩ := hB
      have hgc := Guard.compile_active g B env x hx hgb
      by_cases hg : g.cont env x
      · obtain ⟨fa, hfa, hva⟩ := iha env (by simpa [hg] using hbranch)
        refine ⟨fa, ?_, ?_⟩
        · simp [GExpr.compileAt, Piece.active_append, active_attachGuards, hgc, hg, hfa]
        · simpa only [GExpr.contAt, if_pos hg] using hva
      · obtain ⟨fb, hfb, hvb⟩ := ihb env (by simpa [hg] using hbranch)
        refine ⟨fb, ?_, ?_⟩
        · simp [GExpr.compileAt, Piece.active_append, active_attachGuards, hgc, hg, hfb]
        · simpa only [GExpr.contAt, if_neg hg] using hvb
  | min a b iha ihb =>
      obtain ⟨ha, hb⟩ := hB
      obtain ⟨fa, hfa, hva⟩ := iha env ha
      obtain ⟨fb, hfb, hvb⟩ := ihb env hb
      obtain ⟨f, hf, hv⟩ := extremumPieces_active true (a.compileAt B env) (b.compileAt B env)
        fa fb x hfa hfb
      exact ⟨f, hf, by simpa [GExpr.contAt, hva, hvb] using hv⟩
  | max a b iha ihb =>
      obtain ⟨ha, hb⟩ := hB
      obtain ⟨fa, hfa, hva⟩ := iha env ha
      obtain ⟨fb, hfb, hvb⟩ := ihb env hb
      obtain ⟨f, hf, hv⟩ := extremumPieces_active false (a.compileAt B env) (b.compileAt B env)
        fa fb x hfa hfb
      exact ⟨f, hf, by simpa [GExpr.contAt, hva, hvb] using hv⟩
  | sum lo hi body ih =>
      obtain ⟨hlo, hhi, hbody⟩ := hB
      have hcl := IExpr.compile_active lo B env x hx hlo
      have hch := IExpr.compile_active hi B env x hx hhi
      obtain ⟨f, hf, hv⟩ := foldZeroPieces_active (GExpr.indices (lo.cont env x) (hi.cont env x))
        (fun i => body.compileAt B (i :: env)) (fun i => body.contAt (i :: env) x) x
        (fun i hi => ih (i :: env) (hbody i hi))
      refine ⟨f, ?_, hv⟩
      change Piece.active x (Piece.bind
        (Piece.pair (fun l h => (l, h)) (lo.compile B env) (hi.compile B env))
        (fun bounds => (GExpr.indices bounds.1 bounds.2).foldl
          (fun acc i => Piece.pair addForms acc (body.compileAt B (i :: env))) zeroPieces)) = [f]
      rw [Piece.active_bind, Piece.active_pair, hcl, hch]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil] using hf
  | labels order body ih =>
      exact foldZeroPieces_active order (fun i => body.compileAt B (i :: env))
        (fun i => body.contAt (i :: env) x) x (fun i hi => ih (i :: env) (hB i hi))
  | residue a =>
      let k : ℤ := ⌊a.cont env x⌋
      refine ⟨⟨a.slope.eval env, a.intercept.eval env - k⟩, ?_, ?_⟩
      · have hf := floorPieces_active B env a.toAffine x hx hB
        change Piece.active x ((floorPieces B env a.toAffine).map
          (Piece.map (fun j : ℤ => (⟨a.slope.eval env, a.intercept.eval env - j⟩ : Form)))) = _
        rw [Piece.active_map, hf]
        rfl
      · exact residue_formValue a env k x hx

#print axioms GExpr.compile_active

end CatalanCore.Uniform.Content.Generic.UR
