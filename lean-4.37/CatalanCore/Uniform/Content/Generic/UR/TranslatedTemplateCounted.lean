module

public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprContent
public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprWindowRead
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GuardedDensity

/-- The counted base uses its formula's own strict intervals, including
its exact endpoint convention, in the existing guarded-expression grammar. -/
def translatedCountedTemplate (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : GExpr :=
  armGSum ((armModeClassTerms D M (u : ZMod (armConductor D)).val).map affineGInterval)

theorem translatedCountedTemplate_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℝ) :
    (translatedCountedTemplate D M u).cont x = armModeDensity D M (u : ZMod (armConductor D)) x :=
  affineGIntervals_cont _ x

theorem translatedCountedTemplate_scaled (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n p : ℕ) (hn : 0<n) :
    (translatedCountedTemplate D M u).disc n p =
      (n : ℝ)*(translatedCountedTemplate D M u).cont ((p : ℝ)/n) := by
  apply armGSum_scaled _ _ n p hn
  intro E hE
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hE
  exact affineGInterval_scaled t

theorem translatedCountedTemplate_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n p : ℕ) (hn : 0<n) :
    (translatedCountedTemplate D M u).disc n p =
      (n : ℝ)*armModeDensity D M (u : ZMod (armConductor D)) ((p : ℝ)/n) := by
  rw [translatedCountedTemplate_scaled D M u n p hn,translatedCountedTemplate_cont]

#print axioms translatedCountedTemplate
#print axioms translatedCountedTemplate_cont
#print axioms translatedCountedTemplate_scaled
#print axioms translatedCountedTemplate_disc

end CatalanCore.Uniform.Content.Generic.UR
