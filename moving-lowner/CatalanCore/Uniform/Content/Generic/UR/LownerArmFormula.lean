module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmHigher
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
public import CatalanCore.Uniform.Content.Generic.UR.GuardedAffineCellData

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL
open MeasureTheory

/-- The simple counted layer uses all head cuts. Higher orders select their reached layer. -/
@[irreducible]
def translatedArmModeTerms (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List GuardedAffineInterval :=
  if D.collectedTerms.all (fun t => t.2.1 == 1) then translatedArmSimpleModeTerms D M
  else translatedArmHigherModeTerms D M

/-- Select the least signed rate, with the first mode retained on a tie. -/
@[irreducible]
def armLambdaTerms (D : TranslatedArmDesign) : List GuardedAffineInterval :=
  let modeTerms := D.modes.map (translatedArmModeTerms D)
  match modeTerms with
  | [] => []
  | [t] => t
  | t :: ts =>
    let scored := ts.map fun p => (guardedAffineValue .direct p, p)
    (scored.foldl (fun least next => if next.1 < least.1 then next else least)
      (guardedAffineValue .direct t, t)).2

def armLambdaFormula (D : TranslatedArmDesign) : Option ClosedExpr :=
  if D.Covers then
    some ⟨guardedAffineValue .direct (armLambdaTerms D), [], [], [], []⟩
  else none

noncomputable def armLambdaFormulaDensity (D : TranslatedArmDesign) : ℝ → ℝ :=
  guardedAffineDensity .direct (armLambdaTerms D)

noncomputable def armLambdaFormulaCellData (D : TranslatedArmDesign) :
    CellData (armLambdaFormulaDensity D) :=
  guardedAffineDensity_cellData .direct _

/-- Theorem A, by generic guarded affine integration on the selected mode. -/
theorem armLambdaFormula_A (D : TranslatedArmDesign) (e : ClosedExpr)
    (he : armLambdaFormula D = some e) :
    Integrable (armLambdaFormulaDensity D) ∧
      (∫ x : ℝ, armLambdaFormulaDensity D x) = e.eval := by
  by_cases h : D.Covers
  · have hExpr := Option.some.inj (by simpa only [armLambdaFormula, if_pos h] using he)
    subst e
    have hI := guardedAffine_integrable_eval .direct (armLambdaTerms D) (by simp)
    simpa [ClosedExpr.eval, ClosedExpr.evalTerms, armLambdaFormulaDensity] using hI
  · simp [armLambdaFormula, h] at he

#print axioms armLambdaFormula_A

end CatalanCore.Uniform.Content.Generic.UR
