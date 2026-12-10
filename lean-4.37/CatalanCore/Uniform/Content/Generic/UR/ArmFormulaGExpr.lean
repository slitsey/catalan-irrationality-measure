module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GuardedDensity

private def armGZero : GExpr := .affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩

private def armGLine (f : Form) : GExpr := .affine ⟨f.u, .constant 1⟩ ⟨f.v, .constant 1⟩

private def armGAtom (g : RootAtom) : Guard :=
  .affine ⟨.physical, ⟨g.intercept, .constant 1⟩, ⟨g.slope, .constant 1⟩,
    ⟨0, .constant 1⟩⟩ g.strict

private def armGTrue : Guard := .integer (.coefficient (.constant 0)) (.coefficient (.constant 0)) false

private def armGAll (gs : List Guard) : Guard := gs.foldr Guard.and armGTrue

private def armGSum (xs : List GExpr) : GExpr := xs.foldr GExpr.add armGZero

private def armGMax : List Form → GExpr
  | [] => armGZero
  | [f] => armGLine f
  | f :: g :: rest => .max (armGLine f) (armGMax (g :: rest))

private def armGWindow (lo hi : ℚ) : Guard :=
  .and (armGAtom ⟨1, -lo, true⟩) (armGAtom ⟨-1, hi, true⟩)

/-- This is the actual floor site of an arm cut. It has argument
`s.slope + s.intercept * n / p` in the discrete interpretation. -/
def armGSourceFloor (s : LownerCutSource) : IExpr :=
  .floor ⟨.reciprocal, ⟨s.slope, .constant 1⟩, ⟨s.intercept, .constant 1⟩,
    ⟨0, .constant 1⟩⟩

private def armGFloorGuard (s : LownerCutSource) (k : ℤ) : Guard :=
  let floor := armGSourceFloor s
  let literal := IExpr.coefficient (.constant k)
  .and (.integer floor literal false) (.integer literal floor false)

private def armGIndexGuard (a : LownerArmClass) (i : LownerFormulaIndex) : Guard :=
  .and (armGWindow a.lowerEnd a.upperEnd)
    (.and (armGAll (i.band.guards.map armGAtom))
      (armGAll ((a.cuts.zip i.floors).map fun (s, k) => armGFloorGuard s k)))

/-- The exact affine candidates before the winner compiler clips their bands. -/
def armGIndexForms (debit : ℚ) (i : LownerFormulaIndex) (view : LownerCutGroups)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    List Form :=
  let counts := view.windows.map fun w =>
    lownerApplyWindowRead (lownerArmPaired sources) w (lownerReadWindowKey periods sources (lownerWindowKey i heads sources w))
  lownerArmCandidateForms debit counts

theorem armGIndexForms_emit (debit : ℚ) (i : LownerFormulaIndex) (view : LownerCutGroups)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerWinningTerms i.band (armGIndexForms debit i view periods heads sources) =
      lownerArmIndexTerms debit i view periods heads sources := by
  rw [lownerArmIndexTerms]
  rfl

private def armGIndex (a : LownerArmClass) (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    GExpr :=
  .choose (armGIndexGuard a i)
    (armGMax (armGIndexForms debit i view a.periods heads sources)) armGZero

private def armGLow (upper debit : ℚ) : GExpr :=
  .choose (armGWindow 0 upper) (armGLine ⟨debit, 0⟩) armGZero

private def armGSimple (a : LownerArmClass) : GExpr :=
  let debit := -2 * (1 + a.sigma)
  let indices := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  .add (armGLow a.lowerEnd debit)
    (armGSum (indices.map fun i => armGIndex a debit i i.groups
      (a.heads.map LownerArmHead.label) a.prefixes))

private def armGHigher (a : LownerArmClass) : GExpr :=
  let heads := a.heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)
  let tests := heads.map fun h => h.reachTest a.upper
  let indices := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests
  let debit (h : ℕ) : ℚ := -((h : ℚ) + 1) * (1 + a.sigma)
  .add (armGLow (min a.lowerEnd a.upperEnd) (debit (lownerTermDepth a.terms)))
    (armGSum ((lownerReachGroups indices).map fun (mask, group) =>
      let reached := lownerReachedLabels heads mask
      let depth := lownerReachedDepth a.terms reached
      if depth = 0 then armGZero else
        let prefixes := lownerDepthPrefixes a.prefixes reached depth
        armGSum (group.map fun i =>
          let view := lownerReachedCutView i.groups [0, 1] reached
          let projected := { i with groups := view }
          armGIndex a (debit depth) projected view reached prefixes)))

/-- The guarded exact C13 expression before compiling its finite maximum
to affine intervals. One input fixes a mode and one fixes the unit class. -/
def armGExpr (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : GExpr :=
  let a := lownerArmClass D M u
  if D.collectedTerms.all (fun t => t.2.1 == 1) then armGSimple a else armGHigher a

theorem armGSourceFloor_disc (s : LownerCutSource) (n p : ℕ) :
    (armGSourceFloor s).disc [] n p = ⌊(s.slope : ℝ) + (s.intercept : ℝ) * ((n : ℝ) / p)⌋ := by
  simp [armGSourceFloor, IExpr.disc, Affine.disc, Coeff.eval, ICoeff.eval]

theorem armGSourceFloor_cont (s : LownerCutSource) (x : ℝ) :
    (armGSourceFloor s).cont [] x = ⌊(s.slope : ℝ) + (s.intercept : ℝ) * x⁻¹⌋ := by
  simp [armGSourceFloor, IExpr.cont, Affine.cont, Coeff.eval, ICoeff.eval]

private def ArmGGuardExact (g : Guard) : Prop :=
  ∀ n p : ℕ, g.disc [] n p ↔ g.cont [] ((p : ℝ) / n)

private def ArmGScaled (E : GExpr) : Prop :=
  ∀ n p : ℕ, 0 < n → E.disc n p = (n : ℝ) * E.cont ((p : ℝ) / n)

private theorem armGAtom_exact (g : RootAtom) : ArmGGuardExact (armGAtom g) := by
  intro n p
  simp [armGAtom, Guard.disc, Guard.cont, Affine.disc, Affine.cont, Coeff.eval, ICoeff.eval]

private theorem armGAnd_exact {a b : Guard} (ha : ArmGGuardExact a) (hb : ArmGGuardExact b) :
    ArmGGuardExact (.and a b) := by
  intro n p
  exact and_congr (ha n p) (hb n p)

private theorem armGAll_exact (gs : List Guard) (h : ∀ g ∈ gs, ArmGGuardExact g) :
    ArmGGuardExact (armGAll gs) := by
  induction gs with
  | nil =>
    intro n p
    rfl
  | cons g gs ih =>
    change ArmGGuardExact (.and g (armGAll gs))
    exact armGAnd_exact (h g List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem armGFloorGuard_exact (s : LownerCutSource) (k : ℤ) :
    ArmGGuardExact (armGFloorGuard s k) := by
  intro n p
  change ((armGSourceFloor s).disc [] n p ≤ k ∧ k ≤ (armGSourceFloor s).disc [] n p) ↔
    ((armGSourceFloor s).cont [] ((p : ℝ) / n) ≤ k ∧ k ≤ (armGSourceFloor s).cont [] ((p : ℝ) / n))
  simp only [armGSourceFloor_disc, armGSourceFloor_cont, inv_div]

private theorem armGWindow_exact (lo hi : ℚ) : ArmGGuardExact (armGWindow lo hi) :=
  armGAnd_exact (armGAtom_exact _) (armGAtom_exact _)

private theorem armGIndexGuard_exact (a : LownerArmClass) (i : LownerFormulaIndex) :
    ArmGGuardExact (armGIndexGuard a i) := by
  refine armGAnd_exact (armGWindow_exact _ _) (armGAnd_exact (armGAll_exact _ ?_) (armGAll_exact _ ?_))
  · intro g hg
    obtain ⟨atom, _, rfl⟩ := List.mem_map.mp hg
    exact armGAtom_exact atom
  · intro g hg
    obtain ⟨⟨s, k⟩, _, rfl⟩ := List.mem_map.mp hg
    exact armGFloorGuard_exact s k

private theorem armGLine_scaled (f : Form) : ArmGScaled (armGLine f) := by
  intro n p hn
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [armGLine, GExpr.disc, GExpr.cont, GExpr.discAt, GExpr.contAt, Coeff.eval,
    ICoeff.eval, Int.cast_one, mul_one, zero_mul, Rat.cast_zero, add_zero]
  field_simp <;> ring

private theorem armGZero_scaled : ArmGScaled armGZero := by
  intro n p _
  simp [armGZero, GExpr.disc, GExpr.cont, GExpr.discAt, GExpr.contAt, Coeff.eval, ICoeff.eval]

private theorem armGAdd_scaled {A B : GExpr} (hA : ArmGScaled A) (hB : ArmGScaled B) :
    ArmGScaled (.add A B) := by
  intro n p hn
  change A.disc n p + B.disc n p = (n : ℝ) * (A.cont ((p : ℝ) / n) + B.cont ((p : ℝ) / n))
  rw [hA n p hn, hB n p hn, mul_add]

private theorem armGSum_scaled (es : List GExpr) (h : ∀ e ∈ es, ArmGScaled e) :
    ArmGScaled (armGSum es) := by
  induction es with
  | nil => exact armGZero_scaled
  | cons e es ih =>
    change ArmGScaled (.add e (armGSum es))
    exact armGAdd_scaled (h e List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem armGMax_scaled (fs : List Form) : ArmGScaled (armGMax fs) := by
  induction fs with
  | nil => exact armGZero_scaled
  | cons f fs ih =>
    cases fs with
    | nil => exact armGLine_scaled f
    | cons g fs =>
      intro n p hn
      change max ((armGLine f).disc n p) ((armGMax (g :: fs)).disc n p) =
        (n : ℝ) * max ((armGLine f).cont ((p : ℝ) / n)) ((armGMax (g :: fs)).cont ((p : ℝ) / n))
      rw [armGLine_scaled f n p hn, ih n p hn]
      symm
      exact mul_max_of_nonneg _ _ (Nat.cast_nonneg n)

private theorem armGChoose_scaled {g : Guard} {A B : GExpr}
    (hg : ArmGGuardExact g) (hA : ArmGScaled A) (hB : ArmGScaled B) :
    ArmGScaled (.choose g A B) := by
  classical
  intro n p hn
  have h := hg n p
  change (if g.disc [] n p then A.disc n p else B.disc n p) =
    (n : ℝ) * (if g.cont [] ((p : ℝ) / n) then A.cont ((p : ℝ) / n) else B.cont ((p : ℝ) / n))
  rw [if_congr h rfl rfl, hA n p hn, hB n p hn, mul_ite]

private theorem armGIndex_scaled (a : LownerArmClass) (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    ArmGScaled (armGIndex a debit i view heads sources) :=
  armGChoose_scaled (armGIndexGuard_exact a i) (armGMax_scaled _) armGZero_scaled

private theorem armGLow_scaled (lo debit : ℚ) : ArmGScaled (armGLow lo debit) :=
  armGChoose_scaled (armGWindow_exact _ _) (armGLine_scaled _) armGZero_scaled

theorem armGExpr_disc_eq (D : TranslatedArmDesign) (M : TranslatedArmMode) (u n p : ℕ)
    (hn : 0 < n) :
    (armGExpr D M u).disc n p = (n : ℝ) * (armGExpr D M u).cont ((p : ℝ) / n) := by
  suffices h : ArmGScaled (armGExpr D M u) from h n p hn
  unfold armGExpr
  split
  · unfold armGSimple
    dsimp only
    refine armGAdd_scaled (armGLow_scaled _ _) (armGSum_scaled _ ?_)
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact armGIndex_scaled _ _ _ _ _ _
  · unfold armGHigher
    dsimp only
    refine armGAdd_scaled (armGLow_scaled _ _) (armGSum_scaled _ ?_)
    intro e he
    obtain ⟨⟨mask, group⟩, _, rfl⟩ := List.mem_map.mp he
    dsimp only
    split
    · exact armGZero_scaled
    · refine armGSum_scaled _ ?_
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact armGIndex_scaled _ _ _ _ _ _

#print axioms armGExpr_disc_eq

end CatalanCore.Uniform.Content.Generic.UR
