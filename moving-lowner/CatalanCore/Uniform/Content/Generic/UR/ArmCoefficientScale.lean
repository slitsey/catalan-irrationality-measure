module

public import CatalanCore.Uniform.Content.Generic.UR.ArmWindowScale
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmFormula

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

def armLeadingClassTerms (terms : List LownerHurwitzTerm) (reached : List ℕ) (d : ℕ) :
    List LownerHurwitzTerm :=
  terms.filter fun t => reached.contains t.label && t.order == d

/-- Structural coefficient transport on one prime class. Lower-order terms can
change independently because they do not enter the leading block. -/
structure ArmClassLeadingScale (a b : LownerArmClass) : Prop where
  suffix : b.sigma = a.sigma
  heads : b.heads = a.heads
  depth : lownerTermDepth b.terms = lownerTermDepth a.terms
  reachedDepth : ∀ reached, lownerReachedDepth b.terms reached = lownerReachedDepth a.terms reached
  leading : ∀ reached, ∃ c : ℚ, c ≠ 0 ∧
    let d := lownerReachedDepth a.terms reached
    armLeadingClassTerms b.terms reached d =
      (armLeadingClassTerms a.terms reached d).map (armScaleHurwitzTerm c)

/-- The inputs of the translated higher-order formula are the only data in the
scaling condition. No rank, score, guard value, or prime computation is assumed. -/
structure ArmLeadingScale (D E : TranslatedArmDesign) : Prop where
  modes : E.modes = D.modes
  shifts : E.shifts = D.shifts
  higherD : D.collectedTerms.all (fun t => t.2.1 == 1) ≠ true
  higherE : E.collectedTerms.all (fun t => t.2.1 == 1) ≠ true
  classScale : ∀ M u, ArmClassLeadingScale (lownerArmClass D M u) (lownerArmClass E M u)

private theorem armLeadingPrefixes_eq (a : LownerArmClass) (reached : List ℕ) (d : ℕ) :
    lownerDepthPrefixes a.prefixes reached d =
      (armLeadingClassTerms a.terms reached d).map (fun t => (t, t.prefix a.periods)) := by
  rw [lownerDepthPrefixes, LownerArmClass.prefixes, List.filter_map]
  rfl

private theorem armLeadingPrefixes_scale (B A : LownerArmClass) (reached : List ℕ) (d : ℕ)
    (c : ℚ) (hp : B.periods = A.periods)
    (h : armLeadingClassTerms B.terms reached d =
      (armLeadingClassTerms A.terms reached d).map (armScaleHurwitzTerm c)) :
    lownerDepthPrefixes B.prefixes reached d =
      (lownerDepthPrefixes A.prefixes reached d).map (armScalePrefix c) := by
  rw [armLeadingPrefixes_eq, armLeadingPrefixes_eq, h, hp, List.map_map, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, armScalePrefix, armScaleHurwitz_prefix]

theorem armHigherTerms_scale {A B : LownerArmClass} (h : ArmClassLeadingScale A B) :
    B.higherTerms = A.higherTerms := by
  rcases A with ⟨sigma, heads, terms⟩
  rcases B with ⟨sigma', heads', terms'⟩
  obtain ⟨hs, hh, hd, hr, hterms⟩ := h
  dsimp only at hs hh
  subst sigma'
  subst heads'
  rw [LownerArmClass.higherTerms_eq_reference, LownerArmClass.higherTerms_eq_reference]
  unfold LownerArmClass.higherTermsReference
  simp only [LownerArmClass.lowerEnd, LownerArmClass.upperEnd, LownerArmClass.upper,
    LownerArmClass.periods, LownerArmClass.cuts]
  dsimp only at hd hr hterms ⊢
  rw [hd]
  apply congrArg (List.cons _)
  apply List.flatMap_congr
  rintro ⟨mask, indices⟩ _
  dsimp only
  set reached := lownerReachedLabels
    (heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)) mask
  rw [hr reached]
  by_cases hz : lownerReachedDepth terms reached = 0
  · simp only [if_pos hz]
  simp only [if_neg hz]
  apply List.flatMap_congr
  intro index _
  obtain ⟨c, hc, hLead⟩ := hterms reached
  have hP := armLeadingPrefixes_scale ⟨sigma, heads, terms'⟩ ⟨sigma, heads, terms⟩
    reached (lownerReachedDepth terms reached) c rfl hLead
  rw [hP]
  exact armIndexTerms_scale c hc _ _ _ _ _ _

/-- Common nonzero multipliers at the maximal reached order preserve the
public signed value. This is the leading-block specialization used for the
opened mixed zeta-three planes. -/
theorem armLambdaFormula_eq_of_leadingScale {D E : TranslatedArmDesign}
    (hD : D.Covers) (hE : E.Covers) (h : ArmLeadingScale D E) :
    armLambdaFormula E = armLambdaFormula D := by
  have hMode (M : TranslatedArmMode) : translatedArmModeTerms E M = translatedArmModeTerms D M := by
    simp only [translatedArmModeTerms, if_neg h.higherE, if_neg h.higherD,
      translatedArmHigherModeTerms, h.shifts]
    apply congrArg (lownerArmUnitAverage _)
    funext u
    exact armHigherTerms_scale (h.classScale M u)
  have hTerms : armLambdaTerms E = armLambdaTerms D := by
    have hm : E.modes.map (translatedArmModeTerms E) = D.modes.map (translatedArmModeTerms D) := by
      rw [h.modes]
      exact List.map_congr_left fun M _ => hMode M
    unfold armLambdaTerms
    rw [hm]
  simp only [armLambdaFormula, if_pos hD, if_pos hE, hTerms]

#print axioms armLambdaFormula_eq_of_leadingScale

end CatalanCore.Uniform.Content.Generic.UR
