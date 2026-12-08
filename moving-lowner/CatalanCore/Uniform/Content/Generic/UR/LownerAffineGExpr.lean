module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineBulkBound
public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExprWF
public import CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExprWF
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter HOL GuardedDensity MeasureTheory Set

/-- Use the same class expression for the exact symbolic candidates at a live
index. The polynomial zero tests have already selected the list of forms. -/
def armAffineGIndex (a : LownerArmClass) (i : LownerFormulaIndex) (forms : List Form) : GExpr :=
  .choose (armGIndexGuard a i) (armGMax forms) armGZero

theorem armAffineGIndex_disc_eq (a : LownerArmClass) (i : LownerFormulaIndex)
    (forms : List Form) (n p : ℕ) (hn : 0 < n) :
    (armAffineGIndex a i forms).disc n p =
      (n : ℝ) * (armAffineGIndex a i forms).cont ((p : ℝ) / n) :=
  armGChoose_scaled (armGIndexGuard_exact a i) (armGMax_scaled forms) armGZero_scaled n p hn

theorem armAffineGIndex_ae (a : LownerArmClass) (i : LownerFormulaIndex)
    (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []) (forms : List Form) :
    ∀ᵐ x : ℝ, 0 < x → (armAffineGIndex a i forms).cont x =
      guardedAffineDensity .direct (lownerWinningTerms i.band forms) x := by
  classical
  filter_upwards [armGIndexGuard_ae a [] i hi,
    armWinningTerms_ae i.band (armLiveBand_valid _ _ _ _ _ hi) forms] with x hg hw hx
  change (if (armGIndexGuard a i).cont [] x then (armGMax forms).cont x else armGZero.cont x) = _
  rw [hw, armGZero_cont]
  by_cases h : armBandAt i.band x
  · rw [if_pos h, if_pos ((hg hx).mpr h)]
  · rw [if_neg h, if_neg (fun hg' => h ((hg hx).mp hg'))]

private def affineGInterval (t : GuardedAffineInterval) : GExpr :=
  .choose (armGWindow t.lower t.upper) (armGLine ⟨t.intercept, t.slope⟩) armGZero

private theorem affineGInterval_cont (t : GuardedAffineInterval) (x : ℝ) :
    (affineGInterval t).cont x = t.density .direct x := by
  classical
  change (if (armGWindow t.lower t.upper).cont [] x then
    (armGLine ⟨t.intercept, t.slope⟩).cont x else armGZero.cont x) = _
  rw [armGLine_cont, armGZero_cont]
  by_cases h : x ∈ Ioo (t.lower : ℝ) (t.upper : ℝ)
  · have hlt : t.lower < t.upper := Rat.cast_lt.mp (h.1.trans h.2)
    have hw := (armGWindow_at t.lower t.upper x).mpr h
    simp [hw, hlt, GuardedAffineInterval.density, GuardedCoordinate.physicalWindow,
      indicator_of_mem h, armFormAt]
  · have hw : ¬ (armGWindow t.lower t.upper).cont [] x := fun he =>
      h ((armGWindow_at t.lower t.upper x).mp he)
    simp [hw, GuardedAffineInterval.density, GuardedCoordinate.physicalWindow, indicator_of_notMem h]

private theorem affineGInterval_scaled (t : GuardedAffineInterval) :
    ArmGScaled (affineGInterval t) :=
  armGChoose_scaled (armGWindow_exact _ _) (armGLine_scaled _) armGZero_scaled

private theorem affineGInterval_core (X : ℚ) (hX : 0 < X) (t : GuardedAffineInterval) :
    GExprCore (affineGInterval t) X :=
  GExprCore.choose (armWindowCore X _ _) (GExprCore.affine X hX _ _) (GExprCore.zero X hX)

/-- The finite readoff of the affine mode and unit is represented in the
existing guarded expression language. Its rational guards are unchanged. -/
def armAffineGExpr (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ) : GExpr :=
  armGSum (((affineModeClassTerms A M u).getD []).map affineGInterval)

private theorem affineGIntervals_cont (ts : List GuardedAffineInterval) (x : ℝ) :
    (armGSum (ts.map affineGInterval)).cont x = guardedAffineDensity .direct ts x := by
  induction ts with
  | nil => exact armGZero_cont x
  | cons t ts ih =>
    change (affineGInterval t).cont x + (armGSum (ts.map affineGInterval)).cont x =
      t.density .direct x + guardedAffineDensity .direct ts x
    rw [affineGInterval_cont, ih]

theorem armAffineGExpr_cont (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ZMod (affineConductor A)) (x : ℝ) :
    (armAffineGExpr A M u.val).cont x = affineModeDensity A M u x :=
  affineGIntervals_cont _ x

theorem armAffineGExpr_disc_eq (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u n p : ℕ) (hn : 0 < n) :
    (armAffineGExpr A M u).disc n p =
      (n : ℝ) * (armAffineGExpr A M u).cont ((p : ℝ) / n) := by
  apply armGSum_scaled _ _ n p hn
  intro e he
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
  exact affineGInterval_scaled t

noncomputable def armAffineGExpr_wfCore (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (X : ℚ) (hX : 0 < X) : (armAffineGExpr A M u).WFCore X := by
  have h : GExprCore (armAffineGExpr A M u) X := by
    refine GExprCore.sum X hX _ ?_
    intro e he
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
    exact affineGInterval_core X hX t
  exact h.toWFCore hX fun n p hn _ => armAffineGExpr_disc_eq A M u n p hn

#print axioms armAffineGIndex_ae
#print axioms armAffineGExpr_cont
#print axioms armAffineGExpr_disc_eq
#print axioms armAffineGExpr_wfCore

end CatalanCore.Uniform.Content.Generic.UR
