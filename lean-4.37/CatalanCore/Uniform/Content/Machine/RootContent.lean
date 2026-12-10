module

public import CatalanCore.Uniform.Content.Machine.ContentLaw
public import CatalanCore.Uniform.Content.Machine.ClassLiminf

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory Finset
open scoped Topology

section

variable {tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)}
variable (classIntegrate : ℕ → (ℕ → GExpr) → ℚ → Option ClosedExpr)
variable (profileContentCellData : ∀ E : GExpr, CellData E.cont)
variable (classIntegrate_eval : ∀ (M : ℕ) [NeZero M] (E : ℕ → GExpr) {X : ℚ}
    (h : ∀ u < M, Nat.Coprime u M → (E u).WFCore X) {e : ClosedExpr}
    (he : classIntegrate M E X = some e),
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 (X : ℝ), (E r.val).cont x) = e.eval ∧
      e.WF)
include profileContentCellData classIntegrate_eval

/-- CT01. The one content theorem. Cells come from the expression (`profileContentCellData`),
uniform and sparse comparison from `template_wf`, the tail from `tailEmit`. -/
theorem ConstructionType.root_content {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType tailEmit L) (d : Design) (hd : Covers d)
    {e : ClosedExpr}
    (he : classIntegrate (T.conductor d) (T.template (L.compile d)) (T.window d) = some e) :
    (((e.eval + ∑ p ∈ T.special d, ((T.specialRate d p : ℚ) : ℝ) * Real.log p : ℝ)) : EReal) ≤
      liminf (fun k : ℕ =>
        masterIntContent (L.valuation d (L.scale d k))
          (primeWindow ((T.window d : ℝ))⁻¹ (L.scale d k)) 0 (L.scale d k)) atTop := by
  let _ : NeZero (T.conductor d) := ⟨(T.conductor_pos d).ne'⟩
  obtain ⟨K, hMass⟩ := T.bad_mass d hd
  have hEval := (classIntegrate_eval (T.conductor d) (T.template (L.compile d))
    (T.template_wf d hd) he).1
  refine class_liminf_of_template profileContentCellData (T.conductor d) (L.scale d) (L.scale_tendsto d hd)
    (T.window_pos d) (T.template (L.compile d)) (T.template_wf d hd) (L.valuation d)
    (T.special d) (T.special_prime d) (T.conductor_special d) (T.specialScore d)
    (fun p => ((T.specialRate d p : ℚ) : ℝ)) (T.specialRate_tendsto d hd) (T.special_below d hd) (T.bad d) hMass
    (T.bulkL_pos d) ?_ (T.exceptional d hd) ?_
  · intro k p hp hsp hbad hlarge hwindow
    have hbulk := T.bulk_cover d hd k p hp hsp hbad hlarge hwindow
    exact T.template_le_valuation d hd k p hp hbulk hsp hbad
  · rw [hEval]

#print axioms ConstructionType.root_content

end

section

variable {tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)}

/-- CT01b. The root's whole value as one `ClosedExpr`: the integral plus the special-prime log
atoms. Its value is the left side of `root_content`. -/
def ConstructionType.rootValue {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType tailEmit L) (d : Design) (e : ClosedExpr) :
    ClosedExpr :=
  e.add ⟨0, (T.specialList d).map (fun p => (p, T.specialRate d p)), [], [], []⟩

theorem ConstructionType.rootValue_eval {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType tailEmit L) (d : Design) (e : ClosedExpr) :
    (T.rootValue d e).eval =
      e.eval + ∑ p ∈ T.special d, ((T.specialRate d p : ℚ) : ℝ) * Real.log p := by
  rw [ConstructionType.rootValue, ClosedExpr.eval_add]
  congr 1
  simp only [ClosedExpr.eval, ClosedExpr.evalTerms, List.map_map,
    Rat.cast_zero, List.map_nil, List.sum_nil, zero_add, add_zero]
  rw [← List.sum_toFinset _ (T.specialList_nodup d), T.specialList_toFinset d]
  rfl

#print axioms ConstructionType.rootValue_eval

end

end CatalanCore.Uniform.Content.Generic.UR
