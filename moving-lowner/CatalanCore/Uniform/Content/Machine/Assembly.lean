module

public import CatalanCore.Uniform.Content.Machine.RootContent
public import CatalanCore.Uniform.Content.Machine.ClassIntegrate
public import CatalanCore.Uniform.Content.Machine.HeadCompileCorrectness
public import CatalanCore.Uniform.Content.Machine.HeadSizeProvenance
public import CatalanCore.Uniform.Content.Machine.TailCorrect
public import CatalanCore.Uniform.Content.Machine.CellData

/-! Assembly of the shared pipeline (S0). The section binders of the machine are specialised to the
canonical definitions: the head compiler `GExpr.compileHead` (CS01–CS02), the tail emitter
`GExpr.tailEmit` (CS03), the integrator (CS04) and the expression-derived cell data. After this,
every construction type is a `ConstructionType GExpr.tailEmit L`, and its roots use
`classIntegrateC` and `root_contentC` only. -/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open MeasureTheory Set Filter
open scoped Topology

/-- CS04, assembled: the class integrator on the canonical head compiler and tail emitter. -/
def classIntegrateC (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  classIntegrate GExpr.compileHead GExpr.tailEmit M E X

theorem classIntegrateC_eval (M : ℕ) [NeZero M] (E : ℕ → GExpr) {X : ℚ}
    (h : ∀ u < M, Nat.Coprime u M → (E u).WFCore X) {e : ClosedExpr}
    (he : classIntegrateC M E X = some e) :
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 (X : ℝ), (E r.val).cont x) = e.eval ∧
      e.WF :=
  classIntegrate_eval GExpr.compileHead GExpr.tailEmit
    (fun E _ h _ hU hUX => GExpr.compileHead_ae E h hU hUX)
    (fun E _ h _ _ _ he => GExpr.tailEmit_tailAE E h he)
    (fun E _ h _ _ _ he => GExpr.tailEmit_integrable E h he) M E h he

theorem classIntegrateC_success (M : ℕ) (E : ℕ → GExpr) (X : ℚ)
    (h : ∀ u < M, Nat.Coprime u M → (E u).tailEmit X ≠ none) :
    classIntegrateC M E X ≠ none :=
  classIntegrate_success GExpr.compileHead GExpr.tailEmit M E X h

/-- CT01, assembled: the one content theorem on the canonical pipeline. A root is this theorem
applied to its design, plus one kernel check of `T.rootValue d e`. -/
theorem ConstructionType.root_contentC {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType GExpr.tailEmit L) (d : Design)
    (hd : Covers d) {e : ClosedExpr}
    (he : classIntegrateC (T.conductor d) (T.template (L.compile d)) (T.window d) = some e) :
    (((e.eval + ∑ p ∈ T.special d, ((T.specialRate d p : ℚ) : ℝ) * Real.log p : ℝ)) : EReal) ≤
      liminf (fun k : ℕ =>
        masterIntContent (L.valuation d (L.scale d k))
          (primeWindow ((T.window d : ℝ))⁻¹ (L.scale d k)) 0 (L.scale d k)) atTop :=
  ConstructionType.root_content classIntegrateC profileContentCellData
    (fun M _ E _ h _ he => classIntegrateC_eval M E h he) T d hd he

#print axioms classIntegrateC_eval
#print axioms ConstructionType.root_contentC

end CatalanCore.Uniform.Content.Generic.UR
