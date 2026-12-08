module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExprWF
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityAETail
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory HOL GuardedDensity

private def armGEntryEnd (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : ℚ :=
  let a := lownerArmClass D M u
  if D.collectedTerms.all (fun t => t.2.1 == 1) then a.lowerEnd else min a.lowerEnd a.upperEnd

private def armGEntry (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : ℚ :=
  let a := lownerArmClass D M u
  if D.collectedTerms.all (fun t => t.2.1 == 1) then -2 * (1 + a.sigma)
  else -((lownerTermDepth a.terms : ℚ) + 1) * (1 + a.sigma)

private theorem armMaxFold_ge (f : LownerArmHead → ℚ) (xs : List LownerArmHead) (c : ℚ) :
    (∀ a ∈ xs, f a ≤ xs.foldl (fun q h => max q (f h)) c) ∧
      c ≤ xs.foldl (fun q h => max q (f h)) c := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    have h := ih (max c (f a))
    refine ⟨?_, (le_max_left _ _).trans h.2⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (le_max_right _ _).trans h.2
    · exact h.1 b hb

private theorem armEntryEnd_pos (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hD : D.Covers) (hM : M.Covers D.shifts) : 0 < armGEntryEnd D M u := by
  let a := lownerArmClass D M u
  have hlo : 0 < a.lowerEnd := (armModeClass_domain D M u hM).1
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil D.collectedTerms hD.2.1
  have hs : t.1 ∈ D.shifts :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hs' : t.1 ∈ (D.shifts.zipIdx.map Prod.fst) := by
    simpa only [List.zipIdx_map_fst] using hs
  obtain ⟨⟨s, j⟩, hj, hst⟩ := List.mem_map.mp hs'
  let head : LownerArmHead :=
    ⟨j + 2, s, (lownerLambdaPoleIndex s u : ℚ) / s.den, armModeRankMove M s⟩
  have hh : head ∈ a.heads := by
    rw [show a = lownerArmClass D M u from rfl, lownerArmClass]
    exact List.mem_map.mpr ⟨(s, j), hj, rfl⟩
  have hPhase : 0 < head.phase := by
    change 0 < (lownerLambdaPoleIndex s u : ℚ) / s.den
    exact div_pos (by exact_mod_cast (lownerLambdaPoleIndex_bounds s u).1)
      (by exact_mod_cast s.den_pos)
  have hMove : 0 ≤ head.move := armModeRankMove_nonneg M hM s
  have hσ : 0 < a.sigma := by
    rw [show a = lownerArmClass D M u from rfl, lownerArmClass]
    exact armModeRankSuffix_pos M hM
  have hUpper : 0 < a.upper := by unfold LownerArmClass.upper; positivity
  have hf : 0 < (a.upper + head.move) / head.phase :=
    div_pos (add_pos_of_pos_of_nonneg hUpper hMove) hPhase
  have hhi : 0 < a.upperEnd := hf.trans_le
    ((armMaxFold_ge (fun h => (a.upper + h.move) / h.phase) a.heads 0).1 head hh)
  unfold armGEntryEnd
  split
  · exact hlo
  · exact lt_min hlo hhi

private theorem armWindow_cont (lo hi : ℚ) (x : ℝ) :
    (armGWindow lo hi).cont [] x ↔ (lo : ℝ) < x ∧ x < (hi : ℝ) := by
  simp [armGWindow, armGAtom, Guard.cont, Affine.cont, Coeff.eval, ICoeff.eval] <;>
    constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem armGZero_cont (x : ℝ) : armGZero.cont x = 0 := by
  simp [armGZero, GExpr.cont, GExpr.contAt, Coeff.eval]

private theorem armGIndex_cont_zero (a : LownerArmClass) (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (x : ℝ) (hx : x ≤ (a.lowerEnd : ℝ)) :
    (armGIndex a debit i view heads sources).cont x = 0 := by
  classical
  have hg : ¬ (armGIndexGuard a i).cont [] x := by
    intro h
    exact (not_lt_of_ge hx) ((armWindow_cont _ _ _).mp h.1).1
  simpa only [armGIndex, GExpr.cont, GExpr.contAt, if_neg hg] using armGZero_cont x

private theorem armGSum_cont_zero (xs : List GExpr) (x : ℝ) (h : ∀ e ∈ xs, e.cont x = 0) :
    (armGSum xs).cont x = 0 := by
  induction xs with
  | nil => exact armGZero_cont x
  | cons e xs ih =>
    change e.cont x + (armGSum xs).cont x = 0
    rw [h e List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht), add_zero]

private theorem armGLow_cont (lo c : ℚ) (x : ℝ) (hx : 0 < x) (hlo : x < (lo : ℝ)) :
    (armGLow lo c).cont x = (c : ℝ) := by
  classical
  have h := (armWindow_cont 0 lo x).mpr ⟨by simpa using hx, hlo⟩
  simp [armGLow, GExpr.cont, GExpr.contAt, h, armGLine, Coeff.eval, ICoeff.eval]

private theorem armGExpr_cont_entry (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x : ℝ) (hx : 0 < x) (hlo : x < (armGEntryEnd D M u : ℝ)) :
    (armGExpr D M u).cont x = (armGEntry D M u : ℝ) := by
  unfold armGExpr armGEntryEnd armGEntry at *
  dsimp only at *
  split
  · rename_i h
    rw [if_pos h] at hlo
    unfold armGSimple
    change (armGLow _ _).cont x + (armGSum _).cont x = _
    rw [armGLow_cont _ _ x hx hlo, armGSum_cont_zero]
    · simp
    · intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact armGIndex_cont_zero _ _ _ _ _ _ x hlo.le
  · rename_i h
    rw [if_neg h] at hlo
    have hL := hlo.trans_le (Rat.cast_le.mpr (min_le_left _ _))
    unfold armGHigher
    change (armGLow _ _).cont x + (armGSum _).cont x = _
    rw [armGLow_cont _ _ x hx hlo, armGSum_cont_zero]
    · simp
    · intro e he
      obtain ⟨⟨mask, group⟩, _, rfl⟩ := List.mem_map.mp he
      dsimp only
      split
      · exact armGZero_cont x
      · apply armGSum_cont_zero
        intro e he
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        exact armGIndex_cont_zero _ _ _ _ _ _ x hL.le

private theorem armTailEmit_const (U C : ℚ) :
    guardedTailEmit U 1 [⟨[], ⟨C, 0, 0, 0, 0⟩⟩] = [⟨U, U + 1, ⟨C, 0, 0, 0, 0⟩⟩] := by
  let i := guardedClip U (U + 1) []
  have hlo : i.lower.toRat = U := Rat.num_divInt_den U
  have hhi : i.upper.toRat = U + 1 := Rat.num_divInt_den (U + 1)
  have hv := guardedClip_bounds U (U + 1) []
  have hl : i.live = true :=
    (RootFraction.toRat_lt _ _ hv.1 hv.2.1).mpr (by rw [hlo, hhi]; linarith)
  simp only [guardedTailEmit, List.filterMap_cons, List.filterMap_nil,
    if_pos (show (guardedClip U (U + 1) []).live = true from hl)]
  change ([⟨i.lower.toRat, i.upper.toRat, ⟨C, 0, 0, 0, 0⟩⟩] : List GuardedTailInterval) = _
  rw [hlo, hhi]

/-- The positive low-end cutoff gives a constant reciprocal tail apart
from its period endpoints. The generic-a.e. compiler owns these seams. -/
noncomputable def armGExpr_wf (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hm : M ∈ D.modes) (u : ℕ) (X : ℚ) (hX : 0 < X) :
    (armGExpr D M u).WFAE X := by
  let δ := armGEntryEnd D M u
  let c := armGEntry D M u
  let U : ℚ := 1 + max (1 / X) (1 / δ)
  have hδ : 0 < δ := armEntryEnd_pos D M u hD (hD.2.2.2.2.2 M hm)
  have hU : 0 < U := by
    have h := (one_div_pos.mpr hX).trans_le (le_max_left (1 / X) (1 / δ))
    dsimp [U]
    linarith
  have hUX : 1 / X ≤ U := (le_max_left (1 / X) (1 / δ)).trans (by dsimp [U]; linarith)
  have hInv : (U : ℝ)⁻¹ < (δ : ℝ) := by
    have hc : (0 : ℝ) < U := Rat.cast_pos.mpr hU
    have hδ' : (0 : ℝ) < δ := Rat.cast_pos.mpr hδ
    have hm' : 1 / δ < U := (le_max_right (1 / X) (1 / δ)).trans_lt (by dsimp [U]; linarith)
    have hQ : δ⁻¹ < U := by simpa [one_div] using hm'
    have ht : (δ : ℝ)⁻¹ < (U : ℝ) := by exact_mod_cast hQ
    simpa only [inv_inv] using (inv_lt_inv₀ hc (inv_pos.mpr hδ')).mpr ht
  refine ⟨armGExpr_wfCore D M u X hX, ⟨U, 1, [⟨[], ⟨c, 0, 0, 0, 0⟩⟩], hU, by norm_num, hUX, ?_⟩⟩
  have hSeam : ∀ᵐ x : ℝ, ∀ k : ℤ, x ≠ ((U : ℝ) + (k : ℝ))⁻¹ :=
    ae_all_iff.mpr fun k => volume.ae_ne (((U : ℝ) + (k : ℝ))⁻¹)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hSeam] with x hx hxI
  have hC := armGExpr_cont_entry D M u x hxI.1 (hxI.2.trans hInv)
  let i : ℤ := ⌊x⁻¹ - (U : ℝ)⌋
  have hl : (i : ℝ) + U < x⁻¹ := by
    have h₁ := Int.floor_le (x⁻¹ - (U : ℝ))
    change (i : ℝ) ≤ x⁻¹ - (U : ℝ) at h₁
    refine lt_of_le_of_ne (by linarith only [h₁]) ?_
    intro h
    apply hx i
    rw [← add_comm, h, inv_inv]
  have hu : x⁻¹ < (i : ℝ) + ((U : ℝ) + 1) := by
    have h := Int.lt_floor_add_one (x⁻¹ - (U : ℝ))
    change x⁻¹ - (U : ℝ) < (i : ℝ) + 1 at h
    linarith only [h]
  rw [hC, armTailEmit_const, guardedTailPhysicalDensity, indicator_of_mem hxI]
  have hPhase : x⁻¹ ∈ Ioo ((i : ℝ) + U) ((i : ℝ) + ((U : ℝ) + 1)) := ⟨hl, hu⟩
  simp [guardedTailIntegrand, GuardedTailInterval.phase, TailCoefficients.eval, i,
    Rat.cast_add, hPhase]
  change (c : ℝ) = _
  field_simp [hxI.1.ne'] <;> ring

#print axioms armGExpr_wf

end CatalanCore.Uniform.Content.Generic.UR
