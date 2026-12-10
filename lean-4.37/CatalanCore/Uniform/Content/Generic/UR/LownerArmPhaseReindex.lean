module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmValueAssemble

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- Ordered inputs used by the simple compiler. The phase, rather than the shift numerator,
    determines cuts and digits within a fixed unit. -/
structure LownerSimpleInputs where
  sigma : ℚ
  lower : ℚ
  upper : ℚ
  periods : ℕ
  cuts : List (ℕ × ℚ × ℚ)
  labels : List ℕ
  terms : List (ℕ × ℚ × ℕ × ℚ)
  deriving DecidableEq

def LownerArmClass.simpleInputs (a : LownerArmClass) : LownerSimpleInputs :=
  ⟨a.sigma, a.lowerEnd, a.upperEnd, a.periods,
    a.cuts.map (fun c => (c.label, c.slope, c.intercept)), a.heads.map LownerArmHead.label,
    a.terms.map (fun t => (t.label, t.phase, t.order, t.coefficient))⟩

theorem LownerArmClass.simpleTerms_of_inputs (a b : LownerArmClass)
    (h : a.simpleInputs = b.simpleInputs) : a.simpleTerms = b.simpleTerms := by
  have hs := congrArg LownerSimpleInputs.sigma h
  have hLo := congrArg LownerSimpleInputs.lower h
  have hHi := congrArg LownerSimpleInputs.upper h
  have hN := congrArg LownerSimpleInputs.periods h
  have hLabels := congrArg LownerSimpleInputs.labels h
  change a.sigma = b.sigma at hs
  change a.lowerEnd = b.lowerEnd at hLo
  change a.upperEnd = b.upperEnd at hHi
  change a.periods = b.periods at hN
  change a.heads.map LownerArmHead.label = b.heads.map LownerArmHead.label at hLabels
  have hCuts : a.cuts = b.cuts := by
    have hh := congrArg (fun v => v.cuts.map fun c => (⟨c.1, c.2.1, c.2.2⟩ : LownerCutSource)) h
    have etaCut (c : LownerCutSource) : (⟨c.label, c.slope, c.intercept⟩ : LownerCutSource) = c := by
      cases c
      rfl
    simpa only [simpleInputs, List.map_map, Function.comp_def, etaCut, List.map_id'] using hh
  have hTerms : a.terms = b.terms := by
    have hh := congrArg (fun v => v.terms.map fun t =>
      (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : LownerHurwitzTerm)) h
    have etaTerm (t : LownerHurwitzTerm) :
        (⟨t.label, t.phase, t.order, t.coefficient⟩ : LownerHurwitzTerm) = t := by
      cases t
      rfl
    simpa only [simpleInputs, List.map_map, Function.comp_def, etaTerm, List.map_id'] using hh
  simp only [simpleTerms, prefixes, hs, hLo, hHi, hN, hCuts, hLabels, hTerms]

private theorem sum_simple_rates_of_perm_inputs (as bs : List LownerArmClass)
    (hPerm : (as.map LownerArmClass.simpleInputs).Perm (bs.map LownerArmClass.simpleInputs)) :
    (as.map (fun a => guardedAffineValue .direct a.simpleTerms)).sum =
      (bs.map (fun a => guardedAffineValue .direct a.simpleTerms)).sum := by
  let rate : LownerArmClass → ℚ := fun a => guardedAffineValue .direct a.simpleTerms
  change (as.map rate).sum = (bs.map rate).sum
  induction as generalizing bs with
  | nil =>
    have hLen := hPerm.length_eq
    simp only [List.length_map, List.length_nil, eq_comm] at hLen
    rw [List.length_eq_zero_iff.mp hLen]
  | cons a as ih =>
    have hMem : a.simpleInputs ∈ bs.map LownerArmClass.simpleInputs :=
      hPerm.subset (by simp)
    obtain ⟨b, hb, hKey⟩ := List.mem_map.mp hMem
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
    have hMiddle : (pre ++ b :: post).Perm (b :: (pre ++ post)) := List.perm_middle
    have hTail := hPerm.trans (hMiddle.map LownerArmClass.simpleInputs)
    simp only [List.map_cons, hKey] at hTail
    have hScore : rate a = rate b := by
      exact congrArg (guardedAffineValue .direct) (a.simpleTerms_of_inputs b hKey.symm)
    rw [(hMiddle.map rate).sum_eq]
    simp only [List.map_cons, List.sum_cons, hScore, ih _ hTail.cons_inv]

def lownerSimpleUnitInputs (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List LownerSimpleInputs :=
  (lownerArmUnits D.shifts).map fun u => (lownerArmClass D M u).simpleInputs

/-- Transfer a simple-arm value along a permutation of the descriptor-computed unit inputs. -/
theorem armLambdaFormula_eq_of_simple_unit_perm (D E : TranslatedArmDesign)
    (M N : TranslatedArmMode) (hD : D.Covers) (hE : E.Covers)
    (hMD : D.modes = [M]) (hME : E.modes = [N])
    (hSD : D.collectedTerms.all (fun t => t.2.1 == 1) = true)
    (hSE : E.collectedTerms.all (fun t => t.2.1 == 1) = true)
    (hPerm : (lownerSimpleUnitInputs D M).Perm (lownerSimpleUnitInputs E N)) :
    armLambdaFormula D = armLambdaFormula E := by
  let us := lownerArmUnits D.shifts
  let vs := lownerArmUnits E.shifts
  let ds := us.map (lownerArmClass D M)
  let es := vs.map (lownerArmClass E N)
  have h' : (ds.map LownerArmClass.simpleInputs).Perm (es.map LownerArmClass.simpleInputs) := by
    simpa only [ds, es, us, vs, lownerSimpleUnitInputs, List.map_map, Function.comp_def] using hPerm
  have hSum := sum_simple_rates_of_perm_inputs ds es h'
  have hLen : us.length = vs.length := by
    simpa only [ds, es, List.length_map] using h'.length_eq
  have hDT : translatedArmModeTerms D M =
      lownerArmUnitAverage us (fun u => (lownerArmClass D M u).simpleTerms) := by
    rw [translatedArmModeTerms, ite_eq_left hSD, translatedArmSimpleModeTerms]
  have hET : translatedArmModeTerms E N =
      lownerArmUnitAverage vs (fun u => (lownerArmClass E N u).simpleTerms) := by
    rw [translatedArmModeTerms, ite_eq_left hSE, translatedArmSimpleModeTerms]
  rw [armLambdaFormula_of_single_mode_value D M us _ _ hD hMD hDT rfl,
    armLambdaFormula_of_single_mode_value E N vs _ _ hE hME hET rfl, hLen]
  simp only [ds, es, List.map_map, Function.comp_def] at hSum
  rw [hSum]

#print axioms LownerArmClass.simpleTerms_of_inputs
#print axioms armLambdaFormula_eq_of_simple_unit_perm

end CatalanCore.Uniform.Content.Generic.UR
