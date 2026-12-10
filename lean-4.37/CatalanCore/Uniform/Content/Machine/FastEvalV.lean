module

public import CatalanCore.Uniform.Content.Machine.Assembly

/-! CT03V. A fast evaluator proved equal in VALUE to the type's template integral (v2.1 §5: "a
pruning step enters only as a proved-equal evaluator over the type's whole guard domain").

Λ stays defined as the integral of the type's template, computed by the shared integrator
`classIntegrateC`. A pruning evaluator (for example Beta's B0) runs the same shared integrator on a
smaller expression. The integrator splits a max at every crossing of its forms, so dropping a
dominated form changes the `ClosedExpr` term list but not its value. Equality of values is
therefore the notion of "proved equal" here, as for the §4b reductions of a `ClosedExpr`.
`root_content` reads only the value, so `root_content_fastC` gives the same content theorem.
This is additive: `ConstructionType.FastEval` and every existing theorem are unchanged. -/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter

/-- CT03V. A fast integrator whose output has the value of the template's integral, on the whole
guard domain. -/
structure ConstructionType.FastEvalV {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType GExpr.tailEmit L) where
  run : Design → Option ClosedExpr
  run_eval : ∀ d, Covers d → ∀ e' : ClosedExpr, run d = some e' →
    ∃ e : ClosedExpr,
      classIntegrateC (T.conductor d) (T.template (L.compile d)) (T.window d) = some e ∧
        e.eval = e'.eval ∧ e'.WF

/-- CT01V. The content theorem read through a value-equal fast evaluator. -/
theorem ConstructionType.root_content_fastC {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} {T : ConstructionType GExpr.tailEmit L}
    (F : T.FastEvalV) (d : Design) (hd : Covers d) {e' : ClosedExpr}
    (he' : F.run d = some e') :
    (((e'.eval + ∑ p ∈ T.special d, ((T.specialRate d p : ℚ) : ℝ) * Real.log p : ℝ)) : EReal) ≤
      liminf (fun k : ℕ =>
        masterIntContent (L.valuation d (L.scale d k))
          (primeWindow ((T.window d : ℝ))⁻¹ (L.scale d k)) 0 (L.scale d k)) atTop := by
  obtain ⟨e, he, hval, -⟩ := F.run_eval d hd e' he'
  rw [← hval]
  exact T.root_contentC d hd he

#print axioms ConstructionType.root_content_fastC

end CatalanCore.Uniform.Content.Generic.UR
